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

use crate::pkg_caps::{
    CapKind, CapMask, CapUseSite, ObservedPackageCaps, PackageCapPolicy, PolicyParseError,
    ViolationKind, parse_package_cap_policies, parse_package_cap_policy, verify_capability_sandbox,
};
use crate::sbom::{
    BuildSbomInput, CveAuditVerdict, ReachableFn, SbomBuildError, SbomPackage, SbomVerifyError,
    audit_cve, emit_cyclonedx_json, encode_canonical_sbom, sign_sbom, verify_attestation,
};
use crate::signing::{Ed25519SigningKey, Refused, verify};
use crate::unsafe_audit::{
    TrustedAuditor, UnsafeAuditFailureKind, UnsafeBlockRecord, compute_unsafe_def_hash,
    sign_unsafe_approval, verify_unsafe_audit_trail,
};

fn h(tag: &[u8]) -> [u8; 32] {
    blaze_blake3::hash(tag)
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

            let in_a = LinearGuard::new(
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
