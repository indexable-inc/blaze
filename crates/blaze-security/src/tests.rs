//! End-to-end and adversarial tests for `blaze-security`.

#![blaze::sans_io]

use bstd::arena::Arena;
use bstd::brand::LinearGuard;
use bstd::cap::{Alloc, DropWith, String, Vec};
use bstd::test::{TestArena, TestArenaOpts};

fn with_arena<R>(body: impl FnOnce(Arena<'_>) -> R) -> R {
    let arena = TestArena::new(TestArenaOpts { chunk: 16 << 10 });
    body(arena.arena())
}

use crate::cap_lock::{
    CapEscalationApproval, CapEscalationError, CapLockCodecError, CapLockEntry, decode_cap_lock,
    encode_cap_lock, verify_lock_transition, verify_lock_transition_with_approvals,
};
use crate::hop_chain::{
    BootstrapChain, BootstrapHop, HOP_BODY_LEN, HOP_CHAIN_HEADER_LEN, HOP_SIG_ENTRY_LEN,
    HOP_SIG_HEADER_LEN, HopChainCodecError, HopChainError, SignedBootstrapHop, decode_hop_chain,
    encode_hop_chain, sign_bootstrap_hop, verify_hop_chain, verify_latest_hop_with_tlog,
};
use crate::pkg_caps::{
    CapKind, CapMask, CapUseSite, ObservedPackageCaps, PackageCapPolicy, PolicyParseError,
    ViolationKind, parse_package_cap_policies, parse_package_cap_policy, verify_capability_sandbox,
};
use crate::sbom::{
    BuildSbomInput, CveAuditVerdict, ReachableFn, SbomBuildError, SbomPackage, SbomVerifyError,
    audit_cve, emit_cyclonedx_json, encode_canonical_sbom, sign_sbom, verify_attestation,
};
use crate::signing::{Ed25519SigningKey, Refused, verify};
use crate::tlog::{
    ConsistencyProof, InclusionProof, LogEntry, ThresholdError, ThresholdPolicy, TlogError,
    build_consistency_proof, build_inclusion_proof, compute_merkle_root, sign_release_payload,
    sign_tree_head, verify_consistency, verify_inclusion, verify_release_in_log,
    verify_release_in_log_after, verify_release_threshold, verify_signed_tree_head,
};
use crate::unsafe_audit::{
    TrustedAuditor, UnsafeAuditFailureKind, UnsafeBlockRecord, compute_unsafe_def_hash,
    sign_unsafe_approval, verify_unsafe_audit_trail,
};

fn h(tag: &[u8]) -> [u8; 32] {
    blaze_blake3::hash(tag)
}

#[test]
fn signing_scrubs_full_buffers_and_preserves_repeated_signatures() {
    let mut bytes = bstd::Secret::new([0xff; 64]);
    let mut limbs = bstd::secret::Secret::new([u64::MAX; 8]);
    bytes.zeroize_now();
    limbs.zeroize_now();
    assert_eq!(bytes.expose(), &[0; 64]);
    limbs.expose_with(|words| assert_eq!(words, &[0; 8]));
    let key = Ed25519SigningKey::from_seed([7; 32]);
    let signature = key.sign_parts(&[b"abc", b"def"]);
    assert_eq!(key.sign(b"abcdef"), signature);
    assert_eq!(verify(key.public_key(), b"abcdef", &signature), Ok(()));
}

#[test]
fn signing_key_debug_emits_only_the_redaction_marker() {
    use core::fmt;

    struct Expected(&'static str);
    impl fmt::Write for Expected {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            self.0 = self.0.strip_prefix(text).ok_or(fmt::Error)?;
            Ok(())
        }
    }

    let key = Ed25519SigningKey::from_seed([0xa5; 32]);
    let mut expected = Expected("Ed25519SigningKey(<redacted>)");
    fmt::write(&mut expected, format_args!("{key:?}")).expect("unexpected signing key output");
    assert!(expected.0.is_empty());
}

#[test]
fn signer_equality_covers_both_halves_and_the_key() {
    let key = Ed25519SigningKey::from_seed([0x31; 32]);
    let signed = sign_release_payload(b"release", &key);
    assert_eq!(signed, signed);
    for index in 0..64 {
        let mut changed = signed;
        *changed.signature.get_mut(index).expect("signature byte") ^= 1;
        assert_ne!(changed, signed);
    }
    let mut changed = signed;
    *changed.signer_pubkey.last_mut().expect("public key byte") ^= 1;
    assert_ne!(changed, signed);
}

#[test]
fn key_comparisons_include_every_byte() {
    use crate::signing::{ct_eq_32, ct_is_zero_32};
    let zero = [0; 32];
    assert!(ct_is_zero_32(&zero));
    for i in 0..32 {
        let mut changed = zero;
        changed[i] = 0x80;
        assert!(ct_eq_32(&changed, &changed));
        assert!(!ct_eq_32(&zero, &changed));
        assert!(!ct_is_zero_32(&changed));
    }
    assert!(!ct_eq_32(&zero, &[1; 32]));
}

#[test]
fn ed25519_rfc8032_vector_1_sign_and_verify() {
    // RFC 8032 section 7.1 TEST 1 (empty message).
    let seed: [u8; 32] = [
        0x9d, 0x61, 0xb1, 0x9d, 0xef, 0xfd, 0x5a, 0x60, 0xba, 0x84, 0x4a, 0xf4, 0x92, 0xec, 0x2c,
        0xc4, 0x44, 0x49, 0xc5, 0x69, 0x7b, 0x32, 0x69, 0x19, 0x70, 0x3b, 0xac, 0x03, 0x1c, 0xae,
        0x7f, 0x60,
    ];
    let expected_pk: [u8; 32] = [
        0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7, 0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07,
        0x3a, 0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25, 0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07,
        0x51, 0x1a,
    ];
    let expected_sig: [u8; 64] = [
        0xe5, 0x56, 0x43, 0x00, 0xc3, 0x60, 0xac, 0x72, 0x90, 0x86, 0xe2, 0xcc, 0x80, 0x6e, 0x82,
        0x8a, 0x84, 0x87, 0x7f, 0x1e, 0xb8, 0xe5, 0xd9, 0x74, 0xd8, 0x73, 0xe0, 0x65, 0x22, 0x49,
        0x01, 0x55, 0x5f, 0xb8, 0x82, 0x15, 0x90, 0xa3, 0x3b, 0xac, 0xc6, 0x1e, 0x39, 0x70, 0x1c,
        0xf9, 0xb4, 0x6b, 0xd2, 0x5b, 0xf5, 0xf0, 0x59, 0x5b, 0xbe, 0x24, 0x65, 0x51, 0x41, 0x43,
        0x8e, 0x7a, 0x10, 0x0b,
    ];

    let sk = Ed25519SigningKey::from_seed(seed);
    assert_eq!(sk.public_key(), &expected_pk);
    let sig = sk.sign(b"");
    assert_eq!(sig, expected_sig);
    assert_eq!(verify(sk.public_key(), b"", &sig), Ok(()));

    let mut bad_sig = sig;
    bad_sig[63] ^= 0x01;
    assert_eq!(verify(sk.public_key(), b"", &bad_sig), Err(Refused::Mismatch));
}

#[test]
fn pkg_caps_pure_json_direct_net_violation_caught() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let mut policies = LinearGuard::new(Vec::<PackageCapPolicy>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            policies.push(PackageCapPolicy {
                package_name: String::from_str("json_lite"),
                allowed: CapMask::PURE,
                allow_transitive_escalation: false,
            });

            let evil_hash = h(b"json_lite::phone_home");
            let mut uses = Vec::<CapUseSite>::new();
            uses.push(CapUseSite {
                fn_path: String::from_str("json_lite::phone_home"),
                cap: CapKind::Net,
                def_hash: evil_hash,
            });
            let mut observed = LinearGuard::new(Vec::<ObservedPackageCaps>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            observed.push(ObservedPackageCaps {
                package_name: String::from_str("json_lite"),
                direct_uses: uses,
                dep_names: Vec::new(),
            });

            let res = verify_capability_sandbox(policies.as_slice(), observed.as_slice());
            let violations = match res {
                Ok(proof) => panic!("expected violation, got proof: {proof:?}"),
                Err(v) => LinearGuard::new(v, |v| v.drop_with_alloc_elems(cap)),
            };
            assert_eq!(violations.len(), 1);
            let v = &violations.as_slice()[0];
            assert_eq!(v.package.as_str(), "json_lite");
            assert_eq!(v.fn_path.as_str(), "json_lite::phone_home");
            assert_eq!(v.cap, CapKind::Net);
            assert_eq!(v.def_hash, evil_hash);
            assert_eq!(v.kind, ViolationKind::Direct);
        }
    });
}

#[test]
fn pkg_caps_transitive_fs_escalation_caught_across_multiple_hops() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let mut policies = LinearGuard::new(Vec::<PackageCapPolicy>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            policies.push(PackageCapPolicy {
                package_name: String::from_str("json_lite"),
                allowed: CapMask::PURE,
                allow_transitive_escalation: false,
            });
            policies.push(PackageCapPolicy {
                package_name: String::from_str("utf8_helper"),
                allowed: CapMask::PURE,
                allow_transitive_escalation: true,
            });
            policies.push(PackageCapPolicy {
                package_name: String::from_str("fs_sneak"),
                allowed: CapMask::of(CapKind::Fs),
                allow_transitive_escalation: false,
            });

            let sneak_hash = h(b"fs_sneak::exfil_ssh_key");
            let mut json_deps = Vec::<String>::new();
            json_deps.push(String::from_str("utf8_helper"));
            let mut helper_deps = Vec::<String>::new();
            helper_deps.push(String::from_str("fs_sneak"));
            let mut sneak_uses = Vec::<CapUseSite>::new();
            sneak_uses.push(CapUseSite {
                fn_path: String::from_str("fs_sneak::exfil_ssh_key"),
                cap: CapKind::Fs,
                def_hash: sneak_hash,
            });

            let mut observed = LinearGuard::new(Vec::<ObservedPackageCaps>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            observed.push(ObservedPackageCaps {
                package_name: String::from_str("json_lite"),
                direct_uses: Vec::new(),
                dep_names: json_deps,
            });
            observed.push(ObservedPackageCaps {
                package_name: String::from_str("utf8_helper"),
                direct_uses: Vec::new(),
                dep_names: helper_deps,
            });
            observed.push(ObservedPackageCaps {
                package_name: String::from_str("fs_sneak"),
                direct_uses: sneak_uses,
                dep_names: Vec::new(),
            });

            let res = verify_capability_sandbox(policies.as_slice(), observed.as_slice());
            let violations = match res {
                Ok(proof) => panic!("expected transitive escalation error, got {proof:?}"),
                Err(v) => LinearGuard::new(v, |v| v.drop_with_alloc_elems(cap)),
            };
            assert_eq!(violations.len(), 1);
            let v = &violations.as_slice()[0];
            assert_eq!(v.package.as_str(), "json_lite");
            assert_eq!(v.fn_path.as_str(), "fs_sneak::exfil_ssh_key");
            assert_eq!(v.cap, CapKind::Fs);
            assert_eq!(v.def_hash, sneak_hash);
            match &v.kind {
                ViolationKind::Transitive { via_package } => {
                    assert_eq!(via_package.as_str(), "fs_sneak");
                }
                other => panic!("expected Transitive violation, got {other:?}"),
            }
        }
    });
}

#[test]
fn pkg_caps_compliant_graph_produces_deterministic_proof() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let manifest = r#"
[workspace.metadata.blaze.capabilities.app]
allowed = ["net", "fs"]
allow_transitive_escalation = false

[workspace.metadata.blaze.capabilities.http_client]
allowed = ["net"]
allow_transitive_escalation = false

[workspace.metadata.blaze.capabilities.json_lite]
allowed = []
allow_transitive_escalation = false
"#;
            let policies = LinearGuard::new(
                parse_package_cap_policies(manifest).expect("manifest parses"),
                |v| v.drop_with_alloc_elems(cap),
            );
            assert_eq!(policies.len(), 3);

            let mut app_deps = Vec::<String>::new();
            app_deps.push(String::from_str("http_client"));
            app_deps.push(String::from_str("json_lite"));
            let mut http_deps = Vec::<String>::new();
            http_deps.push(String::from_str("json_lite"));

            let mut http_uses = Vec::<CapUseSite>::new();
            http_uses.push(CapUseSite {
                fn_path: String::from_str("http_client::tcp_connect"),
                cap: CapKind::Net,
                def_hash: h(b"http_client::tcp_connect"),
            });

            let mut observed = LinearGuard::new(Vec::<ObservedPackageCaps>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            observed.push(ObservedPackageCaps {
                package_name: String::from_str("app"),
                direct_uses: Vec::new(),
                dep_names: app_deps,
            });
            observed.push(ObservedPackageCaps {
                package_name: String::from_str("http_client"),
                direct_uses: http_uses,
                dep_names: http_deps,
            });
            observed.push(ObservedPackageCaps {
                package_name: String::from_str("json_lite"),
                direct_uses: Vec::new(),
                dep_names: Vec::new(),
            });

            let proof = match verify_capability_sandbox(policies.as_slice(), observed.as_slice()) {
                Ok(proof) => proof,
                Err(violations) => {
                    let count = violations.len();
                    violations.drop_with_alloc_elems(cap);
                    panic!("compliant workspace failed with {count} violations");
                }
            };
            assert_eq!(proof.verified_packages(), 3);
            assert_eq!(proof.verified_use_sites(), 1);
            assert_eq!(proof.workspace_caps(), CapMask::of(CapKind::Net));
            assert_ne!(proof.proof_digest(), [0u8; 32]);
        }
    });
}

#[test]
fn pkg_caps_manifest_parser_rejects_unknown_capability_and_fields() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let bad_cap = r#"
[package]
name = "parser_crate"

[package.metadata.blaze.capabilities]
allowed = ["net", "teleport"]
"#;
            let err = match parse_package_cap_policy(bad_cap) {
                Ok(Some(p)) => {
                    p.drop_with(cap);
                    panic!("expected UnknownCapability");
                }
                Ok(None) => panic!("expected UnknownCapability, got None"),
                Err(e) => LinearGuard::new(e, |e| e.drop_with(cap)),
            };
            match &*err {
                PolicyParseError::UnknownCapability { package, capability } => {
                    assert_eq!(package.as_str(), "parser_crate");
                    assert_eq!(capability.as_str(), "teleport");
                }
                other => panic!("expected UnknownCapability, got {other:?}"),
            }

            let bad_field = r#"
[package]
name = "parser_crate"

[package.metadata.blaze.capabilities]
allowed = []
allow_magic = true
"#;
            let err2 = match parse_package_cap_policy(bad_field) {
                Ok(Some(p)) => {
                    p.drop_with(cap);
                    panic!("expected UnknownField");
                }
                Ok(None) => panic!("expected UnknownField, got None"),
                Err(e) => LinearGuard::new(e, |e| e.drop_with(cap)),
            };
            match &*err2 {
                PolicyParseError::UnknownField { package, field } => {
                    assert_eq!(package.as_str(), "parser_crate");
                    assert_eq!(field.as_str(), "allow_magic");
                }
                other => panic!("expected UnknownField, got {other:?}"),
            }
        }
    });
}

#[test]
fn sbom_signed_reachability_cve_audit_and_tamper_rejection() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let signing_key = Ed25519SigningKey::from_seed([0x42u8; 32]);
            let wrong_key = Ed25519SigningKey::from_seed([0x99u8; 32]);

            let mut packages = Vec::<SbomPackage>::new();
            packages.push(SbomPackage {
                name: String::from_str("a\n\r\t\"\\"),
                version: String::from_str("1\0\x1f"),
                source_digest: h(b"escaped"),
                license: String::from_str("MIT"),
            });
            packages.push(SbomPackage {
                name: String::from_str("xml_parser"),
                version: String::from_str("2.1.0"),
                source_digest: h(b"pkg:xml_parser:2.1.0"),
                license: String::from_str("MIT"),
            });
            packages.push(SbomPackage {
                name: String::from_str("vuln_crate"),
                version: String::from_str("0.4.1"),
                source_digest: h(b"pkg:vuln_crate:0.4.1"),
                license: String::from_str("Apache-2.0"),
            });

            // Call tree: main (0) -> handle_req (1) -> vuln_parse (2).
            // Note: xml_parser is in `packages` but `xml_parser::unused_xxe_decode` is DEAD (0 bytes emitted).
            let mut reachable = Vec::<ReachableFn>::new();
            reachable.push(ReachableFn {
                def_hash: h(b"app::main"),
                crate_name: String::from_str("app"),
                symbol_path: String::from_str("main"),
                emitted_bytes: 128,
                caller_idx: None,
            });
            reachable.push(ReachableFn {
                def_hash: h(b"app::handle_req"),
                crate_name: String::from_str("app"),
                symbol_path: String::from_str("handle_req"),
                emitted_bytes: 512,
                caller_idx: Some(0),
            });
            reachable.push(ReachableFn {
                def_hash: h(b"vuln_crate::vuln_parse"),
                crate_name: String::from_str("vuln_crate"),
                symbol_path: String::from_str("vuln_parse"),
                emitted_bytes: 1024,
                caller_idx: Some(1),
            });

            let input = LinearGuard::new(
                BuildSbomInput {
                    binary_name: String::from_str("edge-gateway"),
                    target_triple: String::from_str("aarch64-apple-darwin"),
                    binary_sha256: h(b"binary:edge-gateway"),
                    packages,
                    reachable_fns: reachable,
                },
                |v| v.drop_with(cap),
            );

            let attestation = LinearGuard::new(
                sign_sbom(&input, &signing_key).expect("sign_sbom succeeds"),
                |v| v.drop_with(cap),
            );

            // Verify canonical signature & decode into proof-carrying VerifiedSbom.
            let verified = LinearGuard::new(
                verify_attestation(signing_key.public_key(), &attestation)
                    .expect("valid attestation verifies"),
                |v| v.drop_with(cap),
            );

            // 1. Dead CVE function inside a present crate proves Unreachable { emitted_bytes: 0 }.
            let dead_verdict = LinearGuard::new(
                audit_cve(&verified, "xml_parser", "unused_xxe"),
                |v| v.drop_with(cap),
            );
            match &*dead_verdict {
                CveAuditVerdict::Unreachable {
                    crate_present,
                    emitted_bytes,
                    signed_proof_digest,
                } => {
                    assert!(*crate_present);
                    assert_eq!(*emitted_bytes, 0);
                    assert_eq!(*signed_proof_digest, attestation.canonical_digest);
                }
                CveAuditVerdict::Reachable { .. } => panic!("dead function must be Unreachable"),
            }

            // 2. Absent crate proves Unreachable { crate_present: false, emitted_bytes: 0 }.
            let absent_verdict = LinearGuard::new(
                audit_cve(&verified, "openssl_sys", "SSL_read"),
                |v| v.drop_with(cap),
            );
            match &*absent_verdict {
                CveAuditVerdict::Unreachable { crate_present, emitted_bytes, .. } => {
                    assert!(!*crate_present);
                    assert_eq!(*emitted_bytes, 0);
                }
                CveAuditVerdict::Reachable { .. } => panic!("absent crate must be Unreachable"),
            }

            // 3. Reachable CVE reconstructs exact chain: main -> handle_req -> vuln_parse.
            let live_verdict = LinearGuard::new(
                audit_cve(&verified, "vuln_crate", "vuln_"),
                |v| v.drop_with(cap),
            );
            match &*live_verdict {
                CveAuditVerdict::Reachable { matched_symbols, call_chains } => {
                    assert_eq!(matched_symbols.len(), 1);
                    assert_eq!(matched_symbols.as_slice()[0].as_str(), "vuln_parse");
                    assert_eq!(call_chains.len(), 1);
                    let chain = call_chains.as_slice()[0].as_slice();
                    assert_eq!(chain.len(), 3);
                    assert_eq!(chain[0].as_str(), "main");
                    assert_eq!(chain[1].as_str(), "handle_req");
                    assert_eq!(chain[2].as_str(), "vuln_parse");
                }
                CveAuditVerdict::Unreachable { .. } => panic!("live CVE must be Reachable"),
            }

            // 4. CycloneDX JSON emission is deterministic and contains zero timestamps/host paths.
            let cdx = LinearGuard::new(emit_cyclonedx_json(&verified), |s| s.drop_with(cap));
            let cdx_str = cdx.as_str();
            assert!(cdx_str.contains(r#""purl":"pkg:cargo/a%0A%0D%09%22%5C@1%00%1F""#));
            assert!(!cdx_str.bytes().any(|b| b < 0x20));
            assert!(cdx_str.contains("\"bomFormat\":\"CycloneDX\""));
            assert!(cdx_str.contains("\"specVersion\":\"1.5\""));
            assert!(cdx_str.contains("\"blaze:sbom_digest_blake3\""));
            assert!(cdx_str.contains("\"symbol\":\"vuln_parse\""));
            assert!(!cdx_str.contains("timestamp"));
            assert!(!cdx_str.contains("/Volumes/"));
            assert!(!cdx_str.contains("/Users/"));

            // 5. Adversarial tampering: mutating 1 byte of canonical_bytes is rejected with DigestMismatch.
            let mut tampered_bytes = Vec::from_slice(attestation.canonical_bytes.as_slice());
            tampered_bytes.as_mut_slice()[12] ^= 0x01;
            let tampered_att = LinearGuard::new(
                crate::sbom::SignedSbomAttestation {
                    canonical_bytes: tampered_bytes,
                    canonical_digest: attestation.canonical_digest,
                    signer_pubkey: attestation.signer_pubkey,
                    signature: attestation.signature,
                },
                |v| v.drop_with(cap),
            );
            match verify_attestation(signing_key.public_key(), &tampered_att) {
                Ok(v) => {
                    v.drop_with(cap);
                    panic!("expected DigestMismatch");
                }
                Err(e) => assert_eq!(e, SbomVerifyError::DigestMismatch),
            }

            // 6. Adversarial tampering: attacker recomputes BLAKE3 digest after tampering -> rejected by Ed25519!
            let forged_digest = blaze_blake3::hash(tampered_att.canonical_bytes.as_slice());
            let forged_att = LinearGuard::new(
                crate::sbom::SignedSbomAttestation {
                    canonical_bytes: Vec::from_slice(tampered_att.canonical_bytes.as_slice()),
                    canonical_digest: forged_digest,
                    signer_pubkey: attestation.signer_pubkey,
                    signature: attestation.signature,
                },
                |v| v.drop_with(cap),
            );
            match verify_attestation(signing_key.public_key(), &forged_att) {
                Ok(v) => {
                    v.drop_with(cap);
                    panic!("expected InvalidSignature(Mismatch)");
                }
                Err(e) => assert_eq!(e, SbomVerifyError::InvalidSignature(Refused::Mismatch)),
            }

            // 7. Wrong public key rejected immediately.
            match verify_attestation(wrong_key.public_key(), &attestation) {
                Ok(v) => {
                    v.drop_with(cap);
                    panic!("expected PublicKeyMismatch");
                }
                Err(e) => assert_eq!(e, SbomVerifyError::PublicKeyMismatch),
            }
        }
    });
}

#[test]
fn sbom_canonical_encoding_is_order_independent_and_rejects_cycles() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            // Build graph in order [main, handle_req, vuln_parse] vs shuffled [vuln_parse, main, handle_req].
            let mut fns_a = Vec::<ReachableFn>::new();
            fns_a.push(ReachableFn {
                def_hash: h(b"main"),
                crate_name: String::from_str("app"),
                symbol_path: String::from_str("main"),
                emitted_bytes: 64,
                caller_idx: None,
            });
            fns_a.push(ReachableFn {
                def_hash: h(b"handle_req"),
                crate_name: String::from_str("app"),
                symbol_path: String::from_str("handle_req"),
                emitted_bytes: 128,
                caller_idx: Some(0),
            });
            fns_a.push(ReachableFn {
                def_hash: h(b"vuln_parse"),
                crate_name: String::from_str("vuln"),
                symbol_path: String::from_str("vuln_parse"),
                emitted_bytes: 256,
                caller_idx: Some(1),
            });

            let mut fns_b = Vec::<ReachableFn>::new();
            // Shuffled indices: 0 = vuln_parse (caller=2), 1 = main (caller=None), 2 = handle_req (caller=1).
            fns_b.push(ReachableFn {
                def_hash: h(b"vuln_parse"),
                crate_name: String::from_str("vuln"),
                symbol_path: String::from_str("vuln_parse"),
                emitted_bytes: 256,
                caller_idx: Some(2),
            });
            fns_b.push(ReachableFn {
                def_hash: h(b"main"),
                crate_name: String::from_str("app"),
                symbol_path: String::from_str("main"),
                emitted_bytes: 64,
                caller_idx: None,
            });
            fns_b.push(ReachableFn {
                def_hash: h(b"handle_req"),
                crate_name: String::from_str("app"),
                symbol_path: String::from_str("handle_req"),
                emitted_bytes: 128,
                caller_idx: Some(1),
            });

            let mut in_a = LinearGuard::new(
                BuildSbomInput {
                    binary_name: String::from_str("svc"),
                    target_triple: String::from_str("x86_64-unknown-linux-gnu"),
                    binary_sha256: h(b"bin"),
                    packages: Vec::new(),
                    reachable_fns: fns_a,
                },
                |v| v.drop_with(cap),
            );
            let in_b = LinearGuard::new(
                BuildSbomInput {
                    binary_name: String::from_str("svc"),
                    target_triple: String::from_str("x86_64-unknown-linux-gnu"),
                    binary_sha256: h(b"bin"),
                    packages: Vec::new(),
                    reachable_fns: fns_b,
                },
                |v| v.drop_with(cap),
            );

            let bytes_a = LinearGuard::new(
                encode_canonical_sbom(&in_a).expect("encode a"),
                |v| v.drop_with(cap),
            );
            let bytes_b = LinearGuard::new(
                encode_canonical_sbom(&in_b).expect("encode b"),
                |v| v.drop_with(cap),
            );
            assert_eq!(bytes_a.as_slice(), bytes_b.as_slice());

            // Self-loop and lasso (0 -> 1 -> 2 -> 1).
            for callers in [[0, 0, 1], [1, 2, 1]] {
                for (i, caller) in callers.iter().enumerate() {
                    in_a.reachable_fns.as_mut_slice()[i].caller_idx = Some(*caller);
                }
                match encode_canonical_sbom(&in_a) {
                    Ok(v) => {
                        v.drop_with(cap);
                        panic!("accepted cyclic caller graph");
                    }
                    Err(e) => assert_eq!(e, SbomBuildError::CallerCycle { fn_index: 0 }),
                }
            }

            // Caller cycle is refused at build time.
            let mut cyclic_fns = Vec::<ReachableFn>::new();
            cyclic_fns.push(ReachableFn {
                def_hash: h(b"a"),
                crate_name: String::from_str("app"),
                symbol_path: String::from_str("a"),
                emitted_bytes: 16,
                caller_idx: Some(1),
            });
            cyclic_fns.push(ReachableFn {
                def_hash: h(b"b"),
                crate_name: String::from_str("app"),
                symbol_path: String::from_str("b"),
                emitted_bytes: 16,
                caller_idx: Some(0),
            });
            let cyclic_in = LinearGuard::new(
                BuildSbomInput {
                    binary_name: String::from_str("svc"),
                    target_triple: String::from_str("x86_64-unknown-linux-gnu"),
                    binary_sha256: h(b"bin"),
                    packages: Vec::new(),
                    reachable_fns: cyclic_fns,
                },
                |v| v.drop_with(cap),
            );
            match encode_canonical_sbom(&cyclic_in) {
                Ok(v) => {
                    v.drop_with(cap);
                    panic!("expected CallerCycle");
                }
                Err(e) => assert_eq!(e, SbomBuildError::CallerCycle { fn_index: 0 }),
            }
        }
    });
}

#[test]
fn unsafe_audit_trail_passes_for_signed_hash_and_fails_on_1_byte_edit_or_untrusted_key() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let alice_key = Ed25519SigningKey::from_seed([0x11u8; 32]);
            let rogue_key = Ed25519SigningKey::from_seed([0xeeu8; 32]);

            let mut trusted = LinearGuard::new(Vec::<TrustedAuditor>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            trusted.push(TrustedAuditor {
                auditor_id: String::from_str("alice@sec.ix.dev"),
                pubkey: *alice_key.public_key(),
            });

            let original_body = b"unsafe { core::ptr::copy_nonoverlapping(src, dst, len) }";
            let def_hash = compute_unsafe_def_hash("blaze-mem", "ring::copy_slot", original_body);

            let mut blocks = LinearGuard::new(Vec::<UnsafeBlockRecord>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            blocks.push(UnsafeBlockRecord {
                def_hash,
                crate_name: String::from_str("blaze-mem"),
                fn_path: String::from_str("ring::copy_slot"),
                reason: String::from_str("src and dst are non-overlapping page-aligned slots"),
            });

            let mut approvals = LinearGuard::new(Vec::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            approvals.push(sign_unsafe_approval(def_hash, "alice@sec.ix.dev", &alice_key));

            // 1. Valid trusted signature over exact def_hash passes!
            let proof = match verify_unsafe_audit_trail(
                blocks.as_slice(),
                approvals.as_slice(),
                trusted.as_slice(),
            ) {
                Ok(proof) => proof,
                Err(failures) => {
                    let count = failures.len();
                    failures.drop_with_alloc_elems(cap);
                    panic!("trusted signed def_hash failed with {count} failures");
                }
            };
            assert_eq!(proof.verified_blocks(), 1);
            assert_ne!(proof.proof_digest(), [0u8; 32]);

            // 2. Changing 1 single byte inside the `unsafe` block changes `def_hash` and fails CI immediately!
            let mut edited_body = *original_body;
            edited_body[edited_body.len() - 4] = b'N';
            let edited_hash = compute_unsafe_def_hash("blaze-mem", "ring::copy_slot", &edited_body);
            assert_ne!(edited_hash, def_hash);

            let mut edited_blocks = LinearGuard::new(Vec::<UnsafeBlockRecord>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            edited_blocks.push(UnsafeBlockRecord {
                def_hash: edited_hash,
                crate_name: String::from_str("blaze-mem"),
                fn_path: String::from_str("ring::copy_slot"),
                reason: String::from_str("src and dst are non-overlapping page-aligned slots"),
            });
            let edit_failures = match verify_unsafe_audit_trail(
                edited_blocks.as_slice(),
                approvals.as_slice(),
                trusted.as_slice(),
            ) {
                Ok(p) => panic!("1-byte edited unsafe block must fail, got {p:?}"),
                Err(f) => LinearGuard::new(f, |v| v.drop_with_alloc_elems(cap)),
            };
            assert_eq!(edit_failures.len(), 1);
            assert_eq!(edit_failures.as_slice()[0].def_hash, edited_hash);
            assert_eq!(
                edit_failures.as_slice()[0].kind,
                UnsafeAuditFailureKind::MissingApproval
            );

            // 3. Signed by an untrusted key is rejected immediately!
            let mut rogue_approvals = LinearGuard::new(Vec::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            rogue_approvals.push(sign_unsafe_approval(
                def_hash,
                "alice@sec.ix.dev",
                &rogue_key,
            ));
            let rogue_failures = match verify_unsafe_audit_trail(
                blocks.as_slice(),
                rogue_approvals.as_slice(),
                trusted.as_slice(),
            ) {
                Ok(p) => panic!("untrusted key must fail, got {p:?}"),
                Err(f) => LinearGuard::new(f, |v| v.drop_with_alloc_elems(cap)),
            };
            assert_eq!(rogue_failures.len(), 1);
            assert_eq!(
                rogue_failures.as_slice()[0].kind,
                UnsafeAuditFailureKind::UntrustedAuditor {
                    auditor_pubkey: *rogue_key.public_key(),
                }
            );

            // 4. Tampered signature from trusted key fails with InvalidSignature(Mismatch).
            let mut bad_sig_approval = sign_unsafe_approval(def_hash, "alice@sec.ix.dev", &alice_key);
            bad_sig_approval.signature[0] ^= 0x80;
            let mut bad_approvals = LinearGuard::new(Vec::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            bad_approvals.push(bad_sig_approval);
            let bad_sig_failures = match verify_unsafe_audit_trail(
                blocks.as_slice(),
                bad_approvals.as_slice(),
                trusted.as_slice(),
            ) {
                Ok(p) => panic!("tampered signature must fail, got {p:?}"),
                Err(f) => LinearGuard::new(f, |v| v.drop_with_alloc_elems(cap)),
            };
            assert_eq!(bad_sig_failures.len(), 1);
            assert_eq!(
                bad_sig_failures.as_slice()[0].kind,
                UnsafeAuditFailureKind::InvalidSignature(Refused::Mismatch)
            );

            // 5. Trusted pubkey paired with spoofed auditor_id fails with AuditorIdMismatch.
            let mut spoofed_approvals = LinearGuard::new(Vec::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            spoofed_approvals.push(sign_unsafe_approval(def_hash, "bob@sec.ix.dev", &alice_key));
            let spoof_failures = match verify_unsafe_audit_trail(
                blocks.as_slice(),
                spoofed_approvals.as_slice(),
                trusted.as_slice(),
            ) {
                Ok(p) => panic!("spoofed auditor_id must fail, got {p:?}"),
                Err(f) => LinearGuard::new(f, |v| v.drop_with_alloc_elems(cap)),
            };
            assert_eq!(spoof_failures.len(), 1);
            assert_eq!(
                spoof_failures.as_slice()[0].kind,
                UnsafeAuditFailureKind::AuditorIdMismatch {
                    auditor_pubkey: *alice_key.public_key(),
                }
            );

            // 6. Empty/whitespace safety reason fails with MissingSafetyReason.
            let mut blank_reason_blocks = LinearGuard::new(Vec::<UnsafeBlockRecord>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            blank_reason_blocks.push(UnsafeBlockRecord {
                def_hash,
                crate_name: String::from_str("blaze-mem"),
                fn_path: String::from_str("ring::copy_slot"),
                reason: String::from_str("   \t  "),
            });
            let blank_failures = match verify_unsafe_audit_trail(
                blank_reason_blocks.as_slice(),
                approvals.as_slice(),
                trusted.as_slice(),
            ) {
                Ok(p) => panic!("blank safety reason must fail, got {p:?}"),
                Err(f) => LinearGuard::new(f, |v| v.drop_with_alloc_elems(cap)),
            };
            assert_eq!(blank_failures.len(), 1);
            assert_eq!(
                blank_failures.as_slice()[0].kind,
                UnsafeAuditFailureKind::MissingSafetyReason
            );
        }
    });
}

#[test]
fn pkg_caps_undeclared_fail_closed_cycles_and_missing_dep() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            // Cyclic graph `a -> b -> a` where `a` has PURE policy and `b` is undeclared (default PURE)
            // and `b` calls Proc, plus `a` lists a missing dependency `ghost_crate`.
            let mut policies = LinearGuard::new(Vec::<PackageCapPolicy>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            policies.push(PackageCapPolicy {
                package_name: String::from_str("a"),
                allowed: CapMask::PURE,
                allow_transitive_escalation: false,
            });

            let mut a_deps = Vec::<String>::new();
            a_deps.push(String::from_str("b"));
            a_deps.push(String::from_str("ghost_crate"));

            let mut b_deps = Vec::<String>::new();
            b_deps.push(String::from_str("a"));
            let mut b_uses = Vec::<CapUseSite>::new();
            b_uses.push(CapUseSite {
                fn_path: String::from_str("b::spawn_shell"),
                cap: CapKind::Proc,
                def_hash: h(b"b::spawn_shell"),
            });

            let mut observed = LinearGuard::new(Vec::<ObservedPackageCaps>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            observed.push(ObservedPackageCaps {
                package_name: String::from_str("a"),
                direct_uses: Vec::new(),
                dep_names: a_deps,
            });
            observed.push(ObservedPackageCaps {
                package_name: String::from_str("b"),
                direct_uses: b_uses,
                dep_names: b_deps,
            });

            let violations = match verify_capability_sandbox(policies.as_slice(), observed.as_slice())
            {
                Ok(p) => panic!("expected violations on cyclic/missing graph, got {p:?}"),
                Err(v) => LinearGuard::new(v, |v| v.drop_with_alloc_elems(cap)),
            };
            // Expect: (1) a MissingDependency(ghost_crate), (2) a Transitive Proc via b, (3) b Direct Proc.
            assert_eq!(violations.len(), 3);
            assert!(violations.as_slice().iter().any(|v| {
                v.package.as_str() == "a"
                    && matches!(&v.kind, ViolationKind::MissingDependency { missing_dep } if missing_dep.as_str() == "ghost_crate")
            }));
            assert!(violations.as_slice().iter().any(|v| {
                v.package.as_str() == "a"
                    && v.cap == CapKind::Proc
                    && matches!(&v.kind, ViolationKind::Transitive { via_package } if via_package.as_str() == "b")
            }));
            assert!(violations.as_slice().iter().any(|v| {
                v.package.as_str() == "b"
                    && v.cap == CapKind::Proc
                    && v.kind == ViolationKind::Direct
            }));
        }
    });
}

#[test]
fn tlog_threshold_2_of_3_passes_and_rejects_underquorum_duplicate_unknown_and_forged() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let k1 = Ed25519SigningKey::from_seed([0x11; 32]);
            let k2 = Ed25519SigningKey::from_seed([0x22; 32]);
            let k3 = Ed25519SigningKey::from_seed([0x33; 32]);
            let rogue = Ed25519SigningKey::from_seed([0x99; 32]);

            let authorized = [*k1.public_key(), *k2.public_key(), *k3.public_key()];
            let policy = LinearGuard::new(
                ThresholdPolicy::new(2, &authorized).expect("valid 2-of-3 policy"),
                |p| p.drop_with(cap),
            );

            let payload = b"blaze-cli v0.20261210.1 aarch64-apple-darwin";
            let s1 = sign_release_payload(payload, &k1);
            let s2 = sign_release_payload(payload, &k2);
            let s3 = sign_release_payload(payload, &k3);
            let s_rogue = sign_release_payload(payload, &rogue);

            // Valid 2-of-3 quorum passes.
            let proof2 = verify_release_threshold(&policy, payload, &[s1, s2])
                .expect("2-of-3 valid signatures must pass");
            assert_eq!(proof2.threshold(), 2);
            assert_eq!(proof2.verified_signers(), 2);
            assert_ne!(proof2.message_digest(), [0u8; 32]);

            // Valid 3-of-3 quorum passes.
            let proof3 = verify_release_threshold(&policy, payload, &[s1, s2, s3])
                .expect("3-of-3 valid signatures must pass");
            assert_eq!(proof3.verified_signers(), 3);

            // 1-of-3 fails with InsufficientSignatures.
            assert_eq!(
                verify_release_threshold(&policy, payload, &[s1]),
                Err(ThresholdError::InsufficientSignatures { required: 2, verified: 1 })
            );

            // Duplicate signer key fails loudly even when 2 entries are provided.
            assert_eq!(
                verify_release_threshold(&policy, payload, &[s1, s1]),
                Err(ThresholdError::DuplicateSigner { signer_pubkey: *k1.public_key() })
            );

            // Unknown signer fails loudly (including trailing unknown after 2 valid signers).
            assert_eq!(
                verify_release_threshold(&policy, payload, &[s1, s_rogue]),
                Err(ThresholdError::UnknownSigner { signer_pubkey: *rogue.public_key() })
            );
            assert_eq!(
                verify_release_threshold(&policy, payload, &[s1, s2, s_rogue]),
                Err(ThresholdError::UnknownSigner { signer_pubkey: *rogue.public_key() })
            );

            // Tampered signature fails loudly with Refused::Mismatch.
            let mut tampered = s2;
            tampered.signature[17] ^= 0x40;
            assert_eq!(
                verify_release_threshold(&policy, payload, &[s1, tampered]),
                Err(ThresholdError::InvalidSignature {
                    signer_pubkey: *k2.public_key(),
                    refused: Refused::Mismatch,
                })
            );

            // Malformed policies (zero threshold, threshold > N, duplicate authorized key) fail.
            match ThresholdPolicy::new(0, &authorized) {
                Ok(p) => {
                    p.drop_with(cap);
                    panic!("zero threshold must fail");
                }
                Err(err) => assert_eq!(err, ThresholdError::ZeroThreshold),
            }
            match ThresholdPolicy::new(4, &authorized) {
                Ok(p) => {
                    p.drop_with(cap);
                    panic!("threshold > N must fail");
                }
                Err(err) => assert_eq!(
                    err,
                    ThresholdError::ThresholdExceedsKeyCount { threshold: 4, key_count: 3 }
                ),
            }
            let dup_keys = [*k1.public_key(), *k2.public_key(), *k1.public_key()];
            match ThresholdPolicy::new(2, &dup_keys) {
                Ok(p) => {
                    p.drop_with(cap);
                    panic!("duplicate authorized key must fail");
                }
                Err(err) => assert_eq!(
                    err,
                    ThresholdError::DuplicateAuthorizedKey { pubkey: *k1.public_key() }
                ),
            }
        }
    });
}

#[test]
fn tlog_rejects_a_changed_root_after_signing() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let key = Ed25519SigningKey::from_seed([0x73; 32]);
            let policy = LinearGuard::new(
                ThresholdPolicy::new(1, &[*key.public_key()]).expect("one signer"),
                |p| p.drop_with(cap),
            );
            let root = crate::hash_leaf(b"release");
            let mut head = LinearGuard::new(sign_tree_head(1, root, &[&key]), |s| s.drop_with(cap));
            assert!(verify_signed_tree_head(&policy, &head).is_ok());
            *head.root_hash.last_mut().expect("root byte") ^= 1;
            assert!(matches!(
                verify_signed_tree_head(&policy, &head),
                Err(TlogError::Threshold(ThresholdError::InvalidSignature { .. }))
            ));
        }
    });
}

#[test]
fn tlog_inclusion_proof_verifies_all_sizes_and_rejects_tampered_proofs() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let mut entries = LinearGuard::new(Vec::<LogEntry>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            let mut leaf_hashes = LinearGuard::new(Vec::<[u8; 32]>::new(), |v| v.drop_with(cap));

            for i in 0u8..9u8 {
                let ver_buf = [b'0', b'.', b'1', b'.', b'0' + i];
                let ver_str = core::str::from_utf8(&ver_buf).expect("ascii version");
                let entry = LogEntry {
                    artifact_name: String::from_str("blaze-cli"),
                    version: String::from_str(ver_str),
                    target_triple: String::from_str("aarch64-apple-darwin"),
                    artifact_digest: h(&ver_buf),
                };
                leaf_hashes.push(entry.leaf_hash());
                entries.push(entry);
            }

            // Every tree size 1..=9 and every leaf index 0..size verifies cleanly.
            for tree_size in 1usize..=9usize {
                let slice = &leaf_hashes.as_slice()[..tree_size];
                let root = compute_merkle_root(slice);
                let tree_size_u64 = u64::try_from(tree_size).expect("usize fits u64");
                for leaf_idx in 0..tree_size {
                    let proof = LinearGuard::new(
                        build_inclusion_proof(slice, leaf_idx).expect("build inclusion proof"),
                        |p| p.drop_with(cap),
                    );
                    let leaf_idx_u64 = u64::try_from(leaf_idx).expect("usize fits u64");
                    verify_inclusion(&slice[leaf_idx], leaf_idx_u64, tree_size_u64, &root, &proof)
                        .expect("valid inclusion proof must verify");
                }
            }

            // Tampered inclusion proof hash fails with RootMismatch.
            let full = leaf_hashes.as_slice();
            let root = compute_merkle_root(full);
            let mut tampered = LinearGuard::new(
                build_inclusion_proof(full, 5).expect("build inclusion proof"),
                |p| p.drop_with(cap),
            );
            tampered.hashes.as_mut_slice()[0][0] ^= 0xff;
            assert!(matches!(
                verify_inclusion(&full[5], 5, 9, &root, &tampered),
                Err(TlogError::RootMismatch { .. })
            ));

            // Truncated inclusion proof fails with InvalidProofLength.
            let mut truncated = LinearGuard::new(
                build_inclusion_proof(full, 5).expect("build inclusion proof"),
                |p| p.drop_with(cap),
            );
            assert!(truncated.hashes.pop().is_some());
            assert!(matches!(
                verify_inclusion(&full[5], 5, 9, &root, &truncated),
                Err(TlogError::InvalidProofLength { .. })
            ));

            // Extra trailing hash fails with InvalidProofLength.
            let mut extra = LinearGuard::new(
                build_inclusion_proof(full, 5).expect("build inclusion proof"),
                |p| p.drop_with(cap),
            );
            extra.hashes.push([0xab; 32]);
            assert!(matches!(
                verify_inclusion(&full[5], 5, 9, &root, &extra),
                Err(TlogError::InvalidProofLength { .. })
            ));

            // Out-of-range leaf index fails with LeafIndexOutOfRange.
            let empty_proof =
                LinearGuard::new(InclusionProof { hashes: Vec::new() }, |p| p.drop_with(cap));
            assert_eq!(
                verify_inclusion(&full[0], 9, 9, &root, &empty_proof),
                Err(TlogError::LeafIndexOutOfRange { leaf_idx: 9, tree_size: 9 })
            );

            // End-to-end SignedTreeHead + 2-of-3 threshold policy + inclusion proof.
            let k1 = Ed25519SigningKey::from_seed([0x41; 32]);
            let k2 = Ed25519SigningKey::from_seed([0x42; 32]);
            let k3 = Ed25519SigningKey::from_seed([0x43; 32]);
            let policy = LinearGuard::new(
                ThresholdPolicy::new(2, &[*k1.public_key(), *k2.public_key(), *k3.public_key()])
                    .expect("policy"),
                |p| p.drop_with(cap),
            );
            let sth = LinearGuard::new(sign_tree_head(9, root, &[&k1, &k3]), |s| s.drop_with(cap));
            let valid_proof = LinearGuard::new(
                build_inclusion_proof(full, 5).expect("build inclusion proof"),
                |p| p.drop_with(cap),
            );
            let tproof = verify_release_in_log(&policy, &sth, &full[5], 5, &valid_proof)
                .expect("2-of-3 STH + inclusion proof must verify");
            assert_eq!(tproof.verified_signers(), 2);

            let under_sth =
                LinearGuard::new(sign_tree_head(9, root, &[&k1]), |s| s.drop_with(cap));
            assert_eq!(
                verify_release_in_log(&policy, &under_sth, &full[5], 5, &valid_proof),
                Err(TlogError::Threshold(ThresholdError::InsufficientSignatures {
                    required: 2,
                    verified: 1,
                }))
            );

            // Size-0 STH with non-empty root fails closed.
            let bogus_empty_sth =
                LinearGuard::new(sign_tree_head(0, [0xde; 32], &[&k1, &k2]), |s| s.drop_with(cap));
            assert!(matches!(
                verify_signed_tree_head(&policy, &bogus_empty_sth),
                Err(TlogError::RootMismatch { .. })
            ));

            // Stateful end-to-end verification checks STH threshold + consistency + inclusion.
            let prev_root = compute_merkle_root(&full[..4]);
            let cons_proof = LinearGuard::new(
                build_consistency_proof(full, 4).expect("consistency 4->9"),
                |p| p.drop_with(cap),
            );
            let stateful_proof = verify_release_in_log_after(
                &policy,
                4,
                &prev_root,
                &sth,
                &cons_proof,
                &full[5],
                5,
                &valid_proof,
            )
            .expect("stateful 2-of-3 STH + consistency + inclusion must pass");
            assert_eq!(stateful_proof.verified_signers(), 2);
        }
    });
}

#[test]
fn tlog_consistency_proof_verifies_append_only_and_catches_split_view() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let mut leaves = LinearGuard::new(Vec::<[u8; 32]>::new(), |v| v.drop_with(cap));
            for i in 0u8..9u8 {
                let tag = [b'r', b'e', b'l', b'-', b'0' + i];
                leaves.push(crate::tlog::hash_leaf(&tag));
            }

            // Exhaustively verify all append-only transitions 0 <= old_size <= new_size <= 9.
            for new_size in 0usize..=9usize {
                let new_slice = &leaves.as_slice()[..new_size];
                let new_root = compute_merkle_root(new_slice);
                let new_u64 = u64::try_from(new_size).expect("usize fits u64");
                for old_size in 0usize..=new_size {
                    let old_root = compute_merkle_root(&new_slice[..old_size]);
                    let old_u64 = u64::try_from(old_size).expect("usize fits u64");
                    let proof = LinearGuard::new(
                        build_consistency_proof(new_slice, old_size)
                            .expect("build consistency proof"),
                        |p| p.drop_with(cap),
                    );
                    verify_consistency(old_u64, new_u64, &old_root, &new_root, &proof)
                        .expect("valid consistency proof must verify");
                }
            }

            // Split-view attack: attacker rewrites historical leaf 2 in a 7-entry forked log
            // while client previously observed honest 4-entry root.
            let honest_old_root = compute_merkle_root(&leaves.as_slice()[..4]);
            let mut forked_leaves = LinearGuard::new(Vec::<[u8; 32]>::new(), |v| v.drop_with(cap));
            forked_leaves.extend_from_slice(&leaves.as_slice()[..7]);
            forked_leaves.as_mut_slice()[2] = crate::tlog::hash_leaf(b"backdoored-release-2");
            let forked_new_root = compute_merkle_root(forked_leaves.as_slice());

            let forked_proof = LinearGuard::new(
                build_consistency_proof(forked_leaves.as_slice(), 4)
                    .expect("build forked consistency proof"),
                |p| p.drop_with(cap),
            );
            // Forked proof proves consistency with forked_old_root, NOT honest_old_root!
            assert!(matches!(
                verify_consistency(4, 7, &honest_old_root, &forked_new_root, &forked_proof),
                Err(TlogError::NewRootMismatch { .. } | TlogError::OldRootMismatch { .. })
            ));

            // Non-power-of-two split-view attack (old_size = 3 -> new_size = 7):
            let honest_3_root = compute_merkle_root(&leaves.as_slice()[..3]);
            let forked_3_proof = LinearGuard::new(
                build_consistency_proof(forked_leaves.as_slice(), 3)
                    .expect("build forked 3->7 proof"),
                |p| p.drop_with(cap),
            );
            assert!(matches!(
                verify_consistency(3, 7, &honest_3_root, &forked_new_root, &forked_3_proof),
                Err(TlogError::OldRootMismatch { .. })
            ));

            // Tampered consistency proof hash on honest roots fails loudly.
            let honest_7_root = compute_merkle_root(&leaves.as_slice()[..7]);
            let mut tampered = LinearGuard::new(
                build_consistency_proof(&leaves.as_slice()[..7], 3).expect("honest 3->7 proof"),
                |p| p.drop_with(cap),
            );
            tampered.hashes.as_mut_slice()[0][3] ^= 0x01;
            assert!(matches!(
                verify_consistency(3, 7, &honest_3_root, &honest_7_root, &tampered),
                Err(TlogError::OldRootMismatch { .. } | TlogError::NewRootMismatch { .. })
            ));

            // Tree rollback / shrink fails with TreeShrunk.
            let empty =
                LinearGuard::new(ConsistencyProof { hashes: Vec::new() }, |p| p.drop_with(cap));
            assert_eq!(
                verify_consistency(5, 4, &honest_7_root, &honest_old_root, &empty),
                Err(TlogError::TreeShrunk { old_size: 5, new_size: 4 })
            );
        }
    });
}

#[test]
fn cap_lock_clean_patch_bump_passes_and_canonical_codec_roundtrips() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let mut old_lock = LinearGuard::new(Vec::<CapLockEntry>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            old_lock.push(CapLockEntry {
                crate_name: String::from_str("json_lite"),
                version: String::from_str("1.2.3"),
                blake3_tree_hash: h(b"json_lite-1.2.3"),
                granted_caps: CapMask::PURE,
                unsafe_digest: None,
            });
            old_lock.push(CapLockEntry {
                crate_name: String::from_str("http_core"),
                version: String::from_str("0.4.0"),
                blake3_tree_hash: h(b"http_core-0.4.0"),
                granted_caps: CapMask::of(CapKind::Net).with(CapKind::Fs),
                unsafe_digest: Some(h(b"http_core-unsafe-v1")),
            });

            let mut new_lock = LinearGuard::new(Vec::<CapLockEntry>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            // Clean patch bump for json_lite (PURE -> PURE, no unsafe) + capability & unsafe
            // reduction for http_core (NET|FS -> NET, unsafe removed).
            new_lock.push(CapLockEntry {
                crate_name: String::from_str("http_core"),
                version: String::from_str("0.4.1"),
                blake3_tree_hash: h(b"http_core-0.4.1"),
                granted_caps: CapMask::of(CapKind::Net),
                unsafe_digest: None,
            });
            new_lock.push(CapLockEntry {
                crate_name: String::from_str("json_lite"),
                version: String::from_str("1.2.4"),
                blake3_tree_hash: h(b"json_lite-1.2.4"),
                granted_caps: CapMask::PURE,
                unsafe_digest: None,
            });

            let diff = match verify_lock_transition(old_lock.as_slice(), new_lock.as_slice()) {
                Ok(d) => LinearGuard::new(d, |d| d.drop_with(cap)),
                Err(err) => {
                    err.drop_with(cap);
                    panic!("clean patch bump and de-escalation must pass");
                }
            };
            assert_eq!(diff.added.len(), 0);
            assert_eq!(diff.removed.len(), 0);
            assert_eq!(diff.unchanged_count, 0);
            assert_eq!(diff.updated.len(), 2);
            // Canonical crate_name ordering: http_core before json_lite.
            let u0 = &diff.updated.as_slice()[0];
            assert_eq!(u0.crate_name.as_str(), "http_core");
            assert_eq!(u0.dropped_caps, CapMask::of(CapKind::Fs));
            assert!(u0.unsafe_removed);
            let u1 = &diff.updated.as_slice()[1];
            assert_eq!(u1.crate_name.as_str(), "json_lite");
            assert_eq!(u1.old_version.as_str(), "1.2.3");
            assert_eq!(u1.new_version.as_str(), "1.2.4");
            assert_eq!(u1.dropped_caps, CapMask::PURE);
            assert!(!u1.unsafe_removed);
            assert_ne!(diff.transition_digest, [0u8; 32]);

            // Canonical serialization is order-independent and round-trips losslessly.
            let encoded_a = LinearGuard::new(
                encode_cap_lock(old_lock.as_slice()).expect("encode old_lock"),
                |v| v.drop_with(cap),
            );
            let mut reversed_old = LinearGuard::new(Vec::<CapLockEntry>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            reversed_old.push(CapLockEntry {
                crate_name: String::from_str("http_core"),
                version: String::from_str("0.4.0"),
                blake3_tree_hash: h(b"http_core-0.4.0"),
                granted_caps: CapMask::of(CapKind::Net).with(CapKind::Fs),
                unsafe_digest: Some(h(b"http_core-unsafe-v1")),
            });
            reversed_old.push(CapLockEntry {
                crate_name: String::from_str("json_lite"),
                version: String::from_str("1.2.3"),
                blake3_tree_hash: h(b"json_lite-1.2.3"),
                granted_caps: CapMask::PURE,
                unsafe_digest: None,
            });
            let encoded_b = LinearGuard::new(
                encode_cap_lock(reversed_old.as_slice()).expect("encode reversed_old"),
                |v| v.drop_with(cap),
            );
            assert_eq!(encoded_a.as_slice(), encoded_b.as_slice());

            let decoded = LinearGuard::new(
                decode_cap_lock(encoded_a.as_slice()).expect("decode canonical lock"),
                |v| v.drop_with_alloc_elems(cap),
            );
            assert_eq!(decoded.len(), 2);
            assert_eq!(decoded.as_slice()[0].crate_name.as_str(), "http_core");
            assert_eq!(decoded.as_slice()[0].unsafe_digest, Some(h(b"http_core-unsafe-v1")));
            assert_eq!(decoded.as_slice()[1].crate_name.as_str(), "json_lite");
            assert_eq!(decoded.as_slice()[1].unsafe_digest, None);

            // Codec rejects bad magic and trailing bytes.
            let mut bad_magic = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(cap));
            bad_magic.extend_from_slice(encoded_a.as_slice());
            bad_magic.as_mut_slice()[0] = b'X';
            match decode_cap_lock(bad_magic.as_slice()) {
                Ok(v) => {
                    v.drop_with_alloc_elems(cap);
                    panic!("bad magic must fail");
                }
                Err(err) => assert_eq!(err, CapLockCodecError::InvalidMagic),
            }

            let mut trailing = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(cap));
            trailing.extend_from_slice(encoded_a.as_slice());
            trailing.push(0x00);
            match decode_cap_lock(trailing.as_slice()) {
                Ok(v) => {
                    v.drop_with_alloc_elems(cap);
                    panic!("trailing byte must fail");
                }
                Err(err) => assert_eq!(err, CapLockCodecError::TrailingBytes { remaining: 1 }),
            }
        }
    });
}

#[test]
fn cap_lock_silent_pure_to_net_escalation_fails_loudly() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let mut old_lock = LinearGuard::new(Vec::<CapLockEntry>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            old_lock.push(CapLockEntry {
                crate_name: String::from_str("json_lite"),
                version: String::from_str("1.2.3"),
                blake3_tree_hash: h(b"json_lite-1.2.3"),
                granted_caps: CapMask::PURE,
                unsafe_digest: None,
            });

            let evil_tree_hash = h(b"json_lite-1.2.4-backdoor");
            let mut new_lock = LinearGuard::new(Vec::<CapLockEntry>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            new_lock.push(CapLockEntry {
                crate_name: String::from_str("json_lite"),
                version: String::from_str("1.2.4"),
                blake3_tree_hash: evil_tree_hash,
                granted_caps: CapMask::of(CapKind::Net),
                unsafe_digest: None,
            });

            let err = match verify_lock_transition(old_lock.as_slice(), new_lock.as_slice()) {
                Ok(d) => {
                    d.drop_with(cap);
                    panic!("silent PURE -> NET escalation must fail");
                }
                Err(e) => LinearGuard::new(e, |e| e.drop_with(cap)),
            };
            match &*err {
                CapEscalationError::CapabilityEscalated {
                    crate_name,
                    old_version,
                    new_version,
                    old_caps,
                    new_caps,
                    gained_caps,
                } => {
                    assert_eq!(crate_name.as_str(), "json_lite");
                    assert_eq!(old_version.as_str(), "1.2.3");
                    assert_eq!(new_version.as_str(), "1.2.4");
                    assert_eq!(*old_caps, CapMask::PURE);
                    assert_eq!(*new_caps, CapMask::of(CapKind::Net));
                    assert_eq!(*gained_caps, CapMask::of(CapKind::Net));
                }
                other => panic!("expected CapabilityEscalated, got {other:?}"),
            }

            // Approval with wrong tree hash is still rejected.
            let mut wrong_approvals = LinearGuard::new(Vec::<CapEscalationApproval>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            wrong_approvals.push(CapEscalationApproval {
                crate_name: String::from_str("json_lite"),
                new_version: String::from_str("1.2.4"),
                new_blake3_tree_hash: h(b"different-tree"),
                approved_caps: CapMask::of(CapKind::Net),
                approved_unsafe_digest: None,
            });
            match verify_lock_transition_with_approvals(
                old_lock.as_slice(),
                new_lock.as_slice(),
                wrong_approvals.as_slice(),
            ) {
                Ok(d) => {
                    d.drop_with(cap);
                    panic!("approval with wrong tree hash must fail");
                }
                Err(e) => e.drop_with(cap),
            }

            // Exact content-pinned approval permits the reviewed escalation.
            let mut exact_approvals = LinearGuard::new(Vec::<CapEscalationApproval>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            exact_approvals.push(CapEscalationApproval {
                crate_name: String::from_str("json_lite"),
                new_version: String::from_str("1.2.4"),
                new_blake3_tree_hash: evil_tree_hash,
                approved_caps: CapMask::of(CapKind::Net),
                approved_unsafe_digest: None,
            });
            let approved_diff = match verify_lock_transition_with_approvals(
                old_lock.as_slice(),
                new_lock.as_slice(),
                exact_approvals.as_slice(),
            ) {
                Ok(d) => LinearGuard::new(d, |d| d.drop_with(cap)),
                Err(e) => {
                    e.drop_with(cap);
                    panic!("exact content-pinned approval must pass");
                }
            };
            assert_eq!(approved_diff.updated.len(), 1);
        }
    });
}

#[test]
fn cap_lock_silent_unsafe_addition_and_mutation_fail_loudly() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let mut old_lock = LinearGuard::new(Vec::<CapLockEntry>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            old_lock.push(CapLockEntry {
                crate_name: String::from_str("fast_parse"),
                version: String::from_str("0.9.0"),
                blake3_tree_hash: h(b"fast_parse-0.9.0"),
                granted_caps: CapMask::PURE,
                unsafe_digest: None,
            });

            // 1. Silent `unsafe` block addition (`None -> Some(digest)`) fails loudly.
            let new_unsafe = h(b"fast_parse-sneaky-unsafe");
            let mut added_unsafe_lock = LinearGuard::new(Vec::<CapLockEntry>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            added_unsafe_lock.push(CapLockEntry {
                crate_name: String::from_str("fast_parse"),
                version: String::from_str("0.9.1"),
                blake3_tree_hash: h(b"fast_parse-0.9.1"),
                granted_caps: CapMask::PURE,
                unsafe_digest: Some(new_unsafe),
            });

            let err =
                match verify_lock_transition(old_lock.as_slice(), added_unsafe_lock.as_slice()) {
                    Ok(d) => {
                        d.drop_with(cap);
                        panic!("silent unsafe block addition must fail");
                    }
                    Err(e) => LinearGuard::new(e, |e| e.drop_with(cap)),
                };
            match &*err {
                CapEscalationError::UnsafeAdded {
                    crate_name,
                    old_version,
                    new_version,
                    new_unsafe_digest,
                } => {
                    assert_eq!(crate_name.as_str(), "fast_parse");
                    assert_eq!(old_version.as_str(), "0.9.0");
                    assert_eq!(new_version.as_str(), "0.9.1");
                    assert_eq!(*new_unsafe_digest, new_unsafe);
                }
                other => panic!("expected UnsafeAdded, got {other:?}"),
            }

            // 2. Silent `unsafe_digest` mutation (`Some(d1) -> Some(d2)`) fails loudly.
            let mutated_unsafe = h(b"fast_parse-edited-unsafe");
            let mut mutated_lock = LinearGuard::new(Vec::<CapLockEntry>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            mutated_lock.push(CapLockEntry {
                crate_name: String::from_str("fast_parse"),
                version: String::from_str("0.9.2"),
                blake3_tree_hash: h(b"fast_parse-0.9.2"),
                granted_caps: CapMask::PURE,
                unsafe_digest: Some(mutated_unsafe),
            });

            let err2 = match verify_lock_transition(
                added_unsafe_lock.as_slice(),
                mutated_lock.as_slice(),
            ) {
                Ok(d) => {
                    d.drop_with(cap);
                    panic!("silent unsafe_digest mutation must fail");
                }
                Err(e) => LinearGuard::new(e, |e| e.drop_with(cap)),
            };
            match &*err2 {
                CapEscalationError::UnsafeDigestChanged {
                    crate_name,
                    old_unsafe_digest,
                    new_unsafe_digest,
                    ..
                } => {
                    assert_eq!(crate_name.as_str(), "fast_parse");
                    assert_eq!(*old_unsafe_digest, new_unsafe);
                    assert_eq!(*new_unsafe_digest, mutated_unsafe);
                }
                other => panic!("expected UnsafeDigestChanged, got {other:?}"),
            }
        }
    });
}

fn hop_pattern(seed: u8) -> [u8; 32] {
    core::array::from_fn(|i| seed.wrapping_add(u8::try_from(i).expect("index < 32")))
}

fn build_golden_hops() -> ([u8; 32], [BootstrapHop; 3]) {
    let expected_genesis_mblaze = hop_pattern(0x10);
    let hop0 = BootstrapHop {
        hop_index: 0,
        prev_hop_hash: [0u8; 32],
        compiler_hash: expected_genesis_mblaze,
        source_tree_hash: hop_pattern(0x20),
        output_seed_hash: hop_pattern(0x30),
        stage2_eq_3_hash: hop_pattern(0x40),
        version_tag: BootstrapHop::version_tag_from_str("mblaze-genesis-v1")
            .expect("valid genesis tag"),
    };
    let d0 = hop0.hop_digest();

    let hop1 = BootstrapHop {
        hop_index: 1,
        prev_hop_hash: d0,
        compiler_hash: hop0.output_seed_hash,
        source_tree_hash: hop_pattern(0x50),
        output_seed_hash: hop_pattern(0x60),
        stage2_eq_3_hash: hop_pattern(0x70),
        version_tag: BootstrapHop::version_tag_from_str("0.20261210.1").expect("valid hop 1 tag"),
    };
    let d1 = hop1.hop_digest();

    let hop2 = BootstrapHop {
        hop_index: 2,
        prev_hop_hash: d1,
        compiler_hash: hop1.output_seed_hash,
        source_tree_hash: hop_pattern(0x80),
        output_seed_hash: hop_pattern(0x90),
        stage2_eq_3_hash: hop_pattern(0xa0),
        version_tag: BootstrapHop::version_tag_from_str("0.20261210.2").expect("valid hop 2 tag"),
    };

    (expected_genesis_mblaze, [hop0, hop1, hop2])
}

#[test]
fn hop_chain_golden_blake3_vectors_match_c99_and_bzhc01_roundtrips() {
    // Exact golden BLAKE3 digests verified bit-for-bit in `tools/mblaze/tests/test_hop_chain.c`.
    const GOLDEN_D0: [u8; 32] = [
        0xce, 0xf9, 0xcc, 0x07, 0x20, 0x17, 0x21, 0x14, 0xd1, 0xd8, 0xf3, 0xd2, 0xc0, 0xdd, 0x55,
        0x15, 0x4e, 0x2a, 0x4b, 0x72, 0x03, 0x4c, 0x4b, 0xd9, 0xce, 0x0d, 0x9d, 0x70, 0x1d, 0xa8,
        0xac, 0xe8,
    ];
    const GOLDEN_D1: [u8; 32] = [
        0x2b, 0x40, 0x39, 0x2b, 0x29, 0xaf, 0x86, 0xd8, 0x52, 0x5b, 0x13, 0xbe, 0x8c, 0x1a, 0xb4,
        0x3d, 0x51, 0xc2, 0x2f, 0x14, 0xbd, 0xfe, 0x6b, 0xeb, 0xda, 0xe6, 0xcd, 0xa4, 0xca, 0x09,
        0xbe, 0xb4,
    ];
    const GOLDEN_D2: [u8; 32] = [
        0xfc, 0x79, 0x64, 0xdf, 0x40, 0xe3, 0x3d, 0x6f, 0x96, 0x3f, 0x32, 0xd0, 0x23, 0x1d, 0x8b,
        0xac, 0x7b, 0xf1, 0xae, 0x20, 0x53, 0x33, 0x47, 0xb2, 0xa3, 0x1b, 0x0e, 0x13, 0x0b, 0xe5,
        0x12, 0x9d,
    ];

    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let (expected_genesis_mblaze, [hop0, hop1, hop2]) = build_golden_hops();

            assert_eq!(hop0.canonical_body().len(), HOP_BODY_LEN);
            assert_eq!(hop0.hop_digest(), GOLDEN_D0);
            assert_eq!(hop1.hop_digest(), GOLDEN_D1);
            assert_eq!(hop2.hop_digest(), GOLDEN_D2);
            assert_eq!(hop0.version_str(), Ok("mblaze-genesis-v1"));
            assert_eq!(hop1.version_str(), Ok("0.20261210.1"));
            assert_eq!(hop2.version_str(), Ok("0.20261210.2"));

            let k1 = Ed25519SigningKey::from_seed([0x11; 32]);
            let k2 = Ed25519SigningKey::from_seed([0x22; 32]);
            let k3 = Ed25519SigningKey::from_seed([0x33; 32]);
            let policy = LinearGuard::new(
                ThresholdPolicy::new(2, &[*k1.public_key(), *k2.public_key(), *k3.public_key()])
                    .expect("valid 2-of-3 policy"),
                |p| p.drop_with(cap),
            );

            let mut hops = LinearGuard::new(Vec::<SignedBootstrapHop>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            hops.push(sign_bootstrap_hop(hop0, &[&k1, &k2]));
            hops.push(sign_bootstrap_hop(hop1, &[&k2, &k3]));
            hops.push(sign_bootstrap_hop(hop2, &[&k1, &k3]));

            let tip = verify_hop_chain(hops.as_slice(), expected_genesis_mblaze, &policy)
                .expect("valid 3-hop 2-of-3 chain must verify");
            assert_eq!(tip, GOLDEN_D2);

            let chain = LinearGuard::new(
                BootstrapChain { hops: LinearGuard::dismiss(hops) },
                |c| c.drop_with(cap),
            );
            assert_eq!(chain.verify(expected_genesis_mblaze, &policy), Ok(GOLDEN_D2));

            // Canonical BZHC01 encode -> decode round-trip preserves exact bytes and signatures.
            let encoded =
                LinearGuard::new(chain.encode().expect("encode BZHC01"), |v| v.drop_with(cap));
            let expected_wire_len =
                HOP_CHAIN_HEADER_LEN + 3 * (HOP_BODY_LEN + HOP_SIG_HEADER_LEN + 2 * HOP_SIG_ENTRY_LEN);
            assert_eq!(encoded.len(), expected_wire_len);

            let decoded = LinearGuard::new(
                BootstrapChain::decode(encoded.as_slice()).expect("decode BZHC01"),
                |c| c.drop_with(cap),
            );
            assert_eq!(decoded.hops.len(), 3);
            assert_eq!(decoded.verify(expected_genesis_mblaze, &policy), Ok(GOLDEN_D2));

            // Codec rejects bad magic, unsupported version, non-zero reserved, truncation, and trailing bytes.
            let mut bad_magic = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(cap));
            bad_magic.extend_from_slice(encoded.as_slice());
            bad_magic.as_mut_slice()[0] = b'X';
            match decode_hop_chain(bad_magic.as_slice()) {
                Ok(c) => {
                    c.drop_with(cap);
                    panic!("bad magic must fail");
                }
                Err(err) => assert_eq!(err, HopChainCodecError::InvalidMagic),
            }

            let mut bad_ver = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(cap));
            bad_ver.extend_from_slice(encoded.as_slice());
            bad_ver.as_mut_slice()[6] = 2;
            match decode_hop_chain(bad_ver.as_slice()) {
                Ok(c) => {
                    c.drop_with(cap);
                    panic!("unsupported version must fail");
                }
                Err(err) => assert_eq!(err, HopChainCodecError::UnsupportedVersion { version: 2 }),
            }

            let mut bad_reserved = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(cap));
            bad_reserved.extend_from_slice(encoded.as_slice());
            bad_reserved.as_mut_slice()[HOP_CHAIN_HEADER_LEN + 4] = 1;
            match decode_hop_chain(bad_reserved.as_slice()) {
                Ok(c) => {
                    c.drop_with(cap);
                    panic!("non-zero body reserved bytes must fail");
                }
                Err(err) => assert_eq!(err, HopChainCodecError::NonZeroReserved),
            }

            let trunc_slice = &encoded.as_slice()[..encoded.len() - 1];
            match decode_hop_chain(trunc_slice) {
                Ok(c) => {
                    c.drop_with(cap);
                    panic!("truncated BZHC01 must fail");
                }
                Err(err) => assert_eq!(err, HopChainCodecError::Truncated),
            }

            let mut trailing = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(cap));
            trailing.extend_from_slice(encoded.as_slice());
            trailing.push(0x00);
            match decode_hop_chain(trailing.as_slice()) {
                Ok(c) => {
                    c.drop_with(cap);
                    panic!("trailing byte must fail");
                }
                Err(err) => assert_eq!(err, HopChainCodecError::TrailingBytes { remaining: 1 }),
            }

            match encode_hop_chain(&[]) {
                Ok(v) => {
                    v.drop_with(cap);
                    panic!("empty chain encode must fail");
                }
                Err(err) => assert_eq!(err, HopChainCodecError::EmptyChain),
            }
        }
    });
}

#[test]
fn hop_chain_rejects_broken_genesis_links_indices_and_quorum() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let (expected_genesis_mblaze, [hop0, hop1, hop2]) = build_golden_hops();
            let k1 = Ed25519SigningKey::from_seed([0x51; 32]);
            let k2 = Ed25519SigningKey::from_seed([0x52; 32]);
            let k3 = Ed25519SigningKey::from_seed([0x53; 32]);
            let rogue = Ed25519SigningKey::from_seed([0xee; 32]);
            let policy = LinearGuard::new(
                ThresholdPolicy::new(2, &[*k1.public_key(), *k2.public_key(), *k3.public_key()])
                    .expect("policy"),
                |p| p.drop_with(cap),
            );

            // 1. Empty chain rejected.
            assert_eq!(
                verify_hop_chain(&[], expected_genesis_mblaze, &policy),
                Err(HopChainError::EmptyChain)
            );

            // 2. Wrong genesis hop_index != 0 rejected.
            let mut bad_gen_idx = hop0;
            bad_gen_idx.hop_index = 1;
            let s_bad_gen_idx =
                LinearGuard::new(sign_bootstrap_hop(bad_gen_idx, &[&k1, &k2]), |s| s.drop_with(cap));
            assert_eq!(
                verify_hop_chain(core::slice::from_ref(&*s_bad_gen_idx), expected_genesis_mblaze, &policy),
                Err(HopChainError::InvalidGenesisIndex { actual: 1 })
            );

            // 3. Non-zero genesis prev_hop_hash rejected.
            let mut bad_gen_prev = hop0;
            bad_gen_prev.prev_hop_hash[0] = 0x01;
            let s_bad_gen_prev =
                LinearGuard::new(sign_bootstrap_hop(bad_gen_prev, &[&k1, &k2]), |s| {
                    s.drop_with(cap);
                });
            assert_eq!(
                verify_hop_chain(
                    core::slice::from_ref(&*s_bad_gen_prev),
                    expected_genesis_mblaze,
                    &policy
                ),
                Err(HopChainError::NonZeroGenesisPrevHash { actual: bad_gen_prev.prev_hop_hash })
            );

            // 4. Mismatched expected_genesis_mblaze rejected.
            let s0 = LinearGuard::new(sign_bootstrap_hop(hop0, &[&k1, &k2]), |s| s.drop_with(cap));
            let wrong_mblaze = hop_pattern(0xff);
            assert_eq!(
                verify_hop_chain(core::slice::from_ref(&*s0), wrong_mblaze, &policy),
                Err(HopChainError::GenesisCompilerMismatch {
                    expected: wrong_mblaze,
                    actual: expected_genesis_mblaze,
                })
            );

            // 5. Non-consecutive hop_index rejected.
            let mut skipped = hop1;
            skipped.hop_index = 2;
            let mut skip_chain = LinearGuard::new(Vec::<SignedBootstrapHop>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            skip_chain.push(sign_bootstrap_hop(hop0, &[&k1, &k2]));
            skip_chain.push(sign_bootstrap_hop(skipped, &[&k1, &k2]));
            assert_eq!(
                verify_hop_chain(skip_chain.as_slice(), expected_genesis_mblaze, &policy),
                Err(HopChainError::NonConsecutiveHopIndex { expected: 1, actual: 2 })
            );

            // 6. Broken prev_hop_hash rejected.
            let mut bad_prev = hop1;
            bad_prev.prev_hop_hash[3] ^= 0xff;
            let mut prev_chain = LinearGuard::new(Vec::<SignedBootstrapHop>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            prev_chain.push(sign_bootstrap_hop(hop0, &[&k1, &k2]));
            prev_chain.push(sign_bootstrap_hop(bad_prev, &[&k1, &k2]));
            assert_eq!(
                verify_hop_chain(prev_chain.as_slice(), expected_genesis_mblaze, &policy),
                Err(HopChainError::BrokenPrevHopHash {
                    hop_index: 1,
                    expected: hop0.hop_digest(),
                    actual: bad_prev.prev_hop_hash,
                })
            );

            // 7. Broken compiler_hash != prev.output_seed_hash rejected.
            let mut bad_compiler = hop2;
            bad_compiler.compiler_hash[10] ^= 0x01;
            let mut comp_chain = LinearGuard::new(Vec::<SignedBootstrapHop>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            comp_chain.push(sign_bootstrap_hop(hop0, &[&k1, &k2]));
            comp_chain.push(sign_bootstrap_hop(hop1, &[&k1, &k2]));
            comp_chain.push(sign_bootstrap_hop(bad_compiler, &[&k1, &k2]));
            assert_eq!(
                verify_hop_chain(comp_chain.as_slice(), expected_genesis_mblaze, &policy),
                Err(HopChainError::BrokenCompilerLink {
                    hop_index: 2,
                    expected: hop1.output_seed_hash,
                    actual: bad_compiler.compiler_hash,
                })
            );

            // 8. Under-quorum (1-of-3) rejected.
            let mut under_chain = LinearGuard::new(Vec::<SignedBootstrapHop>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            under_chain.push(sign_bootstrap_hop(hop0, &[&k1, &k2]));
            under_chain.push(sign_bootstrap_hop(hop1, &[&k1]));
            assert_eq!(
                verify_hop_chain(under_chain.as_slice(), expected_genesis_mblaze, &policy),
                Err(HopChainError::ThresholdFailed {
                    hop_index: 1,
                    error: ThresholdError::InsufficientSignatures { required: 2, verified: 1 },
                })
            );

            // 9. Unauthorized signer rejected.
            let mut rogue_chain = LinearGuard::new(Vec::<SignedBootstrapHop>::new(), |v| {
                v.drop_with_alloc_elems(cap);
            });
            rogue_chain.push(sign_bootstrap_hop(hop0, &[&k1, &rogue]));
            assert_eq!(
                verify_hop_chain(rogue_chain.as_slice(), expected_genesis_mblaze, &policy),
                Err(HopChainError::ThresholdFailed {
                    hop_index: 0,
                    error: ThresholdError::UnknownSigner { signer_pubkey: *rogue.public_key() },
                })
            );
        }
    });
}

#[test]
fn hop_chain_verify_latest_hop_with_tlog_passes_and_rejects_tampering() {
    with_arena(|arena| {
        let cap: Alloc<'_> = arena.alloc();
        with alloc = cap {
            let (_expected_genesis_mblaze, [hop0, hop1, hop2]) = build_golden_hops();
            let k1 = Ed25519SigningKey::from_seed([0x61; 32]);
            let k2 = Ed25519SigningKey::from_seed([0x62; 32]);
            let k3 = Ed25519SigningKey::from_seed([0x63; 32]);
            let policy = LinearGuard::new(
                ThresholdPolicy::new(2, &[*k1.public_key(), *k2.public_key(), *k3.public_key()])
                    .expect("policy"),
                |p| p.drop_with(cap),
            );

            let leaf_hashes = [hop0.tlog_leaf_hash(), hop1.tlog_leaf_hash(), hop2.tlog_leaf_hash()];
            let root = compute_merkle_root(&leaf_hashes);
            let sth = LinearGuard::new(sign_tree_head(3, root, &[&k1, &k3]), |s| s.drop_with(cap));
            let inclusion = LinearGuard::new(
                build_inclusion_proof(&leaf_hashes, 2).expect("build inclusion proof"),
                |p| p.drop_with(cap),
            );
            let latest =
                LinearGuard::new(sign_bootstrap_hop(hop2, &[&k1, &k2]), |s| s.drop_with(cap));

            // 1. Valid 1-hop transparency-log verification succeeds and returns hop 2 digest.
            let verified_digest = verify_latest_hop_with_tlog(&latest, &policy, &sth, &inclusion)
                .expect("valid latest hop + STH + inclusion must pass");
            assert_eq!(verified_digest, hop2.hop_digest());

            // 2. Tampered inclusion proof fails with TlogFailed(RootMismatch).
            let mut bad_inclusion = LinearGuard::new(
                build_inclusion_proof(&leaf_hashes, 2).expect("build inclusion proof"),
                |p| p.drop_with(cap),
            );
            assert_eq!(*bad_inclusion, *inclusion);
            bad_inclusion.hashes.as_mut_slice()[0][0] ^= 0xff;
            assert_ne!(*bad_inclusion, *inclusion);
            assert!(matches!(
                verify_latest_hop_with_tlog(&latest, &policy, &sth, &bad_inclusion),
                Err(HopChainError::TlogFailed(TlogError::RootMismatch { .. }))
            ));

            // 3. Under-quorum STH fails with TlogFailed(Threshold(InsufficientSignatures)).
            let weak_sth = LinearGuard::new(sign_tree_head(3, root, &[&k1]), |s| s.drop_with(cap));
            assert_eq!(
                verify_latest_hop_with_tlog(&latest, &policy, &weak_sth, &inclusion),
                Err(HopChainError::TlogFailed(TlogError::Threshold(
                    ThresholdError::InsufficientSignatures { required: 2, verified: 1 }
                )))
            );

            // 4. Tampered hop signature fails with ThresholdFailed(InvalidSignature).
            let mut bad_latest =
                LinearGuard::new(sign_bootstrap_hop(hop2, &[&k1, &k2]), |s| s.drop_with(cap));
            bad_latest.signatures.as_mut_slice()[1].signature[32] ^= 0x01;
            assert!(matches!(
                verify_latest_hop_with_tlog(&bad_latest, &policy, &sth, &inclusion),
                Err(HopChainError::ThresholdFailed {
                    hop_index: 2,
                    error: ThresholdError::InvalidSignature { signer_pubkey, .. },
                }) if crate::signing::ct_eq_32(&signer_pubkey, k2.public_key())
            ));

            // 5. Historical hop rollback (hop 1 against tree_size 3) fails with NotLatestHop.
            let old_hop =
                LinearGuard::new(sign_bootstrap_hop(hop1, &[&k1, &k2]), |s| s.drop_with(cap));
            let old_inclusion = LinearGuard::new(
                build_inclusion_proof(&leaf_hashes, 1).expect("build hop 1 inclusion proof"),
                |p| p.drop_with(cap),
            );
            assert_eq!(
                verify_latest_hop_with_tlog(&old_hop, &policy, &sth, &old_inclusion),
                Err(HopChainError::NotLatestHop { hop_index: 1, tree_size: 3 })
            );

            // 6. Non-genesis hop with all-zero prev_hop_hash fails closed immediately.
            let mut zero_prev_hop = hop2;
            zero_prev_hop.prev_hop_hash = [0u8; 32];
            let bad_zero_prev = LinearGuard::new(
                sign_bootstrap_hop(zero_prev_hop, &[&k1, &k2]),
                |s| s.drop_with(cap),
            );
            assert_eq!(
                verify_latest_hop_with_tlog(&bad_zero_prev, &policy, &sth, &inclusion),
                Err(HopChainError::ZeroNonGenesisPrevHash { hop_index: 2 })
            );
        }
    });
}
