//! Comprehensive unit tests and `blaze-sim` deterministic simulation tests (DST) for `blaze-env`
//! and `blazeOS`. Pure `#![no_std]`, zero `core::fmt`, zero `as` casts, zero `unsafe`.

#![blaze::sans_io]

use blaze_mem::{Frame, Tag};
use blaze_own::{Arena, LinearGuard, cap::String};
use blaze_sim::{Broke, Config, Tape, check};
use blaze_text::{Put, Show};

use crate::{
    AppliedEnvState, ArenaGuard, ArtifactBlake3, ArtifactSha256, ArtifactVerifyInput, BareMetalSpec,
    BlazeVersion, CachedLatestStable, CandidateArtifact, CapProfile, DEFAULT_STABLE_TTL_SECS,
    DarwinDefaultSpec, DefaultChange, Digest32, DotfileChange, EnvDeltaOpts, EnvError, EnvLock,
    EnvVar, FirewallChange, FirewallPortSpec, FreshnessStatus, GenerationId, GenerationLedger,
    HostPlatform, LayerKind, LockedPkg, ManifestDigest, PkgSpec, PureEvalBudget, ReadOnlyTree,
    RepoEnv, RepoKind, RepoValidation, ServiceChange, ServiceSpec, ShellKind,
    SlsaAttestationDigest, SysctlSpec, SystemSpec, Target, UpdateAction, VerifiedArtifact,
    VerifiedEnvLock, VerifiedSwitch, check_blaze_freshness, compute_eval_cache_key,
    compute_shell_delta, decode_ledger, diff_home_specs, diff_system_specs,
    encode_latest_stable_json, encode_ledger, encode_lock, eval_env_source, eval_home_source,
    eval_system_source, is_valid_env_key, parse_latest_stable_json, plan_env_update,
    render_freshness_banner, render_shell_delta, render_shell_hook, validate_repo_env,
    verify_and_decode_lock, verify_artifact, write_shell_escaped,
};

// The text writer borrows a live capability for one render.
fn render<'a>(arena: Arena<'a>, write: impl FnOnce(&mut dyn Put)) -> &'a str {
    blaze_text::text_in_arena(&arena, |out| {
        write(&mut *out);
        out
    })
}

fn test_frame() -> Frame {
    Frame::with_reserve(2 << 20, Tag::Other).expect("reserve test frame")
}

fn make_verified<'a>(
    name: &'a str,
    version: &'a str,
    target: HostPlatform,
    payload: &'a [u8],
    cap: CapProfile,
    arena: Arena<'a>,
) -> VerifiedArtifact<'a> {
    let b3 = ArtifactBlake3::from_bytes(blaze_blake3::hash(payload));
    let sha = ArtifactSha256::from_bytes(blaze_sha256::digest(payload));
    let slsa = SlsaAttestationDigest::from_bytes(blaze_blake3::derive_key(
        "test-slsa-oidc",
        payload,
    ));
    let candidate = CandidateArtifact {
        name,
        exact_version: version,
        target,
        expected_blake3: b3,
        expected_sha256: sha,
        slsa_attestation_digest: slsa,
        cap_manifest_digest: cap.default_manifest_digest(),
    };
    verify_artifact(&ArtifactVerifyInput { candidate, raw_bytes: payload }, arena)
        .expect("verify valid artifact")
}

fn make_lock_for_manifest<'a>(
    layer: LayerKind,
    platform: HostPlatform,
    manifest_digest: ManifestDigest,
    blaze_ver: &'a str,
    blaze_bytes: &'a [u8],
    pkgs: &[LockedPkg<'a>],
    vars: &[EnvVar<'a>],
    arena: Arena<'a>,
) -> VerifiedEnvLock<'a> {
    let blaze_art = make_verified(
        "blaze",
        blaze_ver,
        platform,
        blaze_bytes,
        CapProfile::Workspace,
        arena,
    );
    VerifiedEnvLock::seal(
        EnvLock {
            layer,
            manifest_digest,
            blaze_pin: blaze_art.as_locked(),
            packages: with alloc = arena.alloc() { ArenaGuard::try_from_slice(pkgs) }.expect("copy arena rows"),
            vars: with alloc = arena.alloc() { ArenaGuard::try_from_slice(vars) }.expect("copy arena rows"),
        },
        arena,
    )
    .expect("seal valid lock")
}

#[test]
fn missing_repo_lockfile_in_git_repo_is_hard_refusal() {
    let frame = test_frame();
    let arena = frame.arena();
    let repo_env = RepoEnv::new().with_blaze("0.20261203.0");

    // Inside a Git repo: missing `blaze.lock` MUST fail loudly (Rule 3).
    let err = validate_repo_env(RepoKind::GitRepo, Some(&repo_env), None)
        .expect_err("Git repo without blaze.lock must fail");
    assert_eq!(err, EnvError::MissingRepoLockfile);

    let msg = render(arena, |out| err.show(out));
    assert!(msg.contains("blaze env lock"));
    assert!(msg.contains("blaze update"));

    // Outside a Git repo: unlocked local directory is allowed explicitly.
    let local = validate_repo_env(RepoKind::NonGitDir, Some(&repo_env), None)
        .expect("non-git local dir");
    assert_eq!(local, RepoValidation::UnlockedLocal);

    // No `blaze.rs`: cleanly reports `NoRepoEnv`.
    let none = validate_repo_env(RepoKind::GitRepo, None, None).expect("no repo env");
    assert_eq!(none, RepoValidation::NoRepoEnv);
}

#[test]
fn stale_repo_lockfile_after_editing_blaze_rs_is_hard_refusal() {
    let frame = test_frame();
    let arena = frame.arena();

    let src_v1 = r#"
        #[blaze::pure]
        pub fn env(host: Target) -> Env {
            Env::new()
                .blaze("0.20261203.0")
                .pkg(Pkg::attested("ripgrep", "14.1.0"))
                .var("EDITOR", "zed")
        }
    "#;
    let env_v1 = eval_env_source(src_v1, Target::DARWIN_AARCH64, PureEvalBudget::SHIPPED, arena)
        .expect("eval v1");
    let ripgrep = make_verified(
        "ripgrep",
        "14.1.0",
        HostPlatform::DarwinAarch64,
        b"ripgrep-bin",
        CapProfile::Workspace,
        arena,
    );
    let lock_v1 = make_lock_for_manifest(
        LayerKind::Repo,
        HostPlatform::DarwinAarch64,
        env_v1.manifest_digest(),
        "0.20261203.0",
        b"blaze-bin-v1",
        &[ripgrep.as_locked()],
        env_v1.vars.as_slice(),
        arena,
    );

    assert!(matches!(
        validate_repo_env(RepoKind::GitRepo, Some(&env_v1), Some(&lock_v1)),
        Ok(RepoValidation::Locked(_))
    ));

    // Edit `blaze.rs` without re-locking -> MUST refuse with `StaleRepoLockfile`.
    let src_v2 = r#"
        #[blaze::pure]
        pub fn env(host: Target) -> Env {
            Env::new()
                .blaze("0.20261204.0")
                .pkg(Pkg::attested("ripgrep", "14.1.0"))
                .var("EDITOR", "zed")
        }
    "#;
    let env_v2 = eval_env_source(src_v2, Target::DARWIN_AARCH64, PureEvalBudget::SHIPPED, arena)
        .expect("eval v2");

    let err = validate_repo_env(RepoKind::GitRepo, Some(&env_v2), Some(&lock_v1))
        .expect_err("stale lockfile must be refused");
    assert_eq!(
        err,
        EnvError::StaleRepoLockfile {
            expected: env_v2.manifest_digest(),
            found: env_v1.manifest_digest(),
        }
    );
    let msg = render(arena, |out| err.show(out));
    assert!(msg.contains("blaze update"));
}

#[test]
fn pure_blaze_dsl_evaluates_platform_branching_and_rejects_impure_effects() {
    let frame = test_frame();
    let arena = frame.arena();

    let src = r#"
        const BLAZE_VER: &str = "0.20261203.0";

        #[blaze::pure]
        pub fn env(host: Target) -> Env {
            let mut e = Env::new()
                .blaze(BLAZE_VER)
                .pkg(Pkg::attested("indexable-inc/blaze", BLAZE_VER).bin("blaze").cap("workspace"))
                .var("HOST_OS", host.os)
                .rule("codegen", "blaze-gen");
            if host.is_darwin() {
                e = e.var("SDK_KIND", "apple");
            } else {
                e = e.var("SDK_KIND", "linux");
            }
            e
        }
    "#;

    let mac = eval_env_source(src, Target::DARWIN_AARCH64, PureEvalBudget::SHIPPED, arena)
        .expect("eval darwin");
    assert_eq!(mac.blaze_version, "0.20261203.0");
    assert_eq!(mac.packages.len(), 1);
    assert_eq!(mac.packages.as_slice()[0].bin, "blaze");
    assert_eq!(mac.packages.as_slice()[0].cap_profile, CapProfile::Workspace);
    assert_eq!(mac.rules.len(), 1);
    assert!(mac.vars.as_slice().contains(&EnvVar { key: "SDK_KIND", value: "apple" }));
    assert!(mac.vars.as_slice().contains(&EnvVar { key: "HOST_OS", value: "macos" }));

    let lin = eval_env_source(src, Target::LINUX_AARCH64, PureEvalBudget::SHIPPED, arena)
        .expect("eval linux");
    assert!(lin.vars.as_slice().contains(&EnvVar { key: "SDK_KIND", value: "linux" }));
    assert_ne!(mac.manifest_digest(), lin.manifest_digest());

    // Deterministic content-addressed eval cache key changes with target or ReadOnlyTree inputs.
    let tree_a = [ReadOnlyTree {
        root: "pins",
        content_digest: Digest32::from_bytes(blaze_blake3::hash(b"v1")),
    }];
    let tree_b = [ReadOnlyTree {
        root: "pins",
        content_digest: Digest32::from_bytes(blaze_blake3::hash(b"v2")),
    }];
    let key1 = compute_eval_cache_key(src, Target::DARWIN_AARCH64, &tree_a);
    let key2 = compute_eval_cache_key(src, Target::DARWIN_AARCH64, &tree_a);
    let key3 = compute_eval_cache_key(src, Target::DARWIN_AARCH64, &tree_b);
    let key4 = compute_eval_cache_key(src, Target::LINUX_AARCH64, &tree_a);
    assert_eq!(key1, key2);
    assert_ne!(key1, key3);
    assert_ne!(key1, key4);

    // Impure effects MUST be rejected (`EffectSet::EMPTY`).
    let bad_fs = r#"
        #[blaze::pure]
        pub fn env(host: Target) -> Env {
            let _ = std::fs::read_to_string("/etc/passwd");
            Env::new()
        }
    "#;
    assert!(matches!(
        eval_env_source(bad_fs, Target::DARWIN_AARCH64, PureEvalBudget::SHIPPED, arena),
        Err(EnvError::PureEvalDisallowedEffect { token: "std", .. })
    ));

    let bad_env_macro = r#"
        #[blaze::pure]
        pub fn env(host: Target) -> Env {
            Env::new().var("SECRET", env!("AWS_SECRET_ACCESS_KEY"))
        }
    "#;
    assert!(matches!(
        eval_env_source(bad_env_macro, Target::DARWIN_AARCH64, PureEvalBudget::SHIPPED, arena),
        Err(EnvError::PureEvalDisallowedEffect { token: "env!", .. })
    ));

    let bad_unsafe = r#"
        #[blaze::pure]
        pub fn env(host: Target) -> Env {
            unsafe { Env::new() }
        }
    "#;
    assert!(matches!(
        eval_env_source(bad_unsafe, Target::DARWIN_AARCH64, PureEvalBudget::SHIPPED, arena),
        Err(EnvError::PureEvalDisallowedEffect { token: "unsafe", .. })
    ));
}

#[test]
fn direnv_entering_and_leaving_repo_switches_path_and_restores_global_env() {
    let frame = test_frame();
    let arena = frame.arena();

    let global_pkg = make_verified(
        "fd",
        "10.0.0",
        HostPlatform::DarwinAarch64,
        b"fd-global-bin",
        CapProfile::ReadOnly,
        arena,
    );
    let global_lock = make_lock_for_manifest(
        LayerKind::Home,
        HostPlatform::DarwinAarch64,
        ManifestDigest::from_bytes(blaze_blake3::hash(b"global-manifest")),
        "0.20261201.0",
        b"blaze-global-0.20261201.0",
        &[global_pkg.as_locked()],
        &[
            EnvVar { key: "EDITOR", value: "zed" },
            EnvVar { key: "GLOBAL_ONLY", value: "keep-me" },
        ],
        arena,
    );

    let repo_pkg = make_verified(
        "ripgrep",
        "14.1.0",
        HostPlatform::DarwinAarch64,
        b"rg-repo-bin",
        CapProfile::ReadOnly,
        arena,
    );
    let repo_lock = make_lock_for_manifest(
        LayerKind::Repo,
        HostPlatform::DarwinAarch64,
        ManifestDigest::from_bytes(blaze_blake3::hash(b"repo-manifest")),
        "0.20261203.0",
        b"blaze-repo-0.20261203.0",
        &[repo_pkg.as_locked()],
        &[
            EnvVar { key: "EDITOR", value: "nvim" },
            EnvVar { key: "REPO_ONLY", value: "active-in-repo" },
        ],
        arena,
    );

    // Step 1: Enter repo from clean shell.
    let empty_state = AppliedEnvState::empty();
    let enter_delta = compute_shell_delta(
        &EnvDeltaOpts {
            blaze_home: "/Users/dev/.blaze",
            global_lock: Some(&global_lock),
            active_repo_lock: Some(&repo_lock),
            prev_state: &empty_state,
        },
        arena,
    )
    .expect("enter repo delta");

    assert!(!enter_delta.no_op);
    assert_eq!(enter_delta.path_prepend.len(), 4);
    // Repo-pinned blaze MUST come FIRST on PATH ahead of global blaze!
    assert!(enter_delta.path_prepend.as_slice()[0]
        .ends_with(repo_lock.lock().blaze_pin.store_rel_path));
    assert!(enter_delta.exports.as_slice().contains(&EnvVar { key: "EDITOR", value: "nvim" }));
    assert!(enter_delta
        .exports
        .as_slice()
        .contains(&EnvVar { key: "REPO_ONLY", value: "active-in-repo" }));
    assert!(enter_delta
        .exports
        .as_slice()
        .contains(&EnvVar { key: "GLOBAL_ONLY", value: "keep-me" }));

    // Build applied state after entering repo.
    let in_repo_state = AppliedEnvState {
        active_env_key: Some(enter_delta.cache_key),
        applied_path_entries: with alloc = arena.alloc() {
            ArenaGuard::try_from_slice(enter_delta.path_prepend.as_slice()).expect("copy arena rows")
        },
        applied_vars: with alloc = arena.alloc() {
            ArenaGuard::try_from_slice(enter_delta.exports.as_slice()).expect("copy arena rows")
        },
    };

    // Step 2: Repeated prompt hook inside same repo -> O(1) cache-key short-circuit `no_op`.
    let repeat_delta = compute_shell_delta(
        &EnvDeltaOpts {
            blaze_home: "/Users/dev/.blaze",
            global_lock: Some(&global_lock),
            active_repo_lock: Some(&repo_lock),
            prev_state: &in_repo_state,
        },
        arena,
    )
    .expect("repeat delta");
    assert!(repeat_delta.no_op);
    assert!(repeat_delta.exports.is_empty());
    assert!(repeat_delta.unsets.is_empty());

    // Step 3: Leave repo (`active_repo_lock = None`) -> cleanly unsets `REPO_ONLY`,
    // removes repo store paths, and restores global `EDITOR=zed` + global PATH!
    let leave_delta = compute_shell_delta(
        &EnvDeltaOpts {
            blaze_home: "/Users/dev/.blaze",
            global_lock: Some(&global_lock),
            active_repo_lock: None,
            prev_state: &in_repo_state,
        },
        arena,
    )
    .expect("leave repo delta");

    assert!(!leave_delta.no_op);
    assert_eq!(leave_delta.unsets.as_slice(), &["REPO_ONLY"]);
    assert_eq!(leave_delta.exports.as_slice(), &[EnvVar { key: "EDITOR", value: "zed" }]);
    assert_eq!(leave_delta.path_remove.len(), 2);
    assert_eq!(leave_delta.path_prepend.len(), 2);
    assert!(leave_delta.path_prepend.as_slice()[0]
        .ends_with(global_lock.lock().blaze_pin.store_rel_path));
}

#[test]
fn shell_escaping_prevents_injection_across_bash_zsh_and_fish() {
    let frame = test_frame();
    let arena = frame.arena();

    let hostile = "hello $(rm -rf /) `id` '; echo pwned #\n\\$HOME \"quoted\"";

    for shell in [ShellKind::Bash, ShellKind::Zsh, ShellKind::Fish] {
        let rendered = render(arena, |out| write_shell_escaped(shell, hostile, out));
        assert!(rendered.starts_with('\''));
        assert!(rendered.ends_with('\''));
        match shell {
            ShellKind::Bash | ShellKind::Zsh => {
                // Single quote escaped as `'\''` so payload cannot break out of single quotes.
                assert!(rendered.contains("'\\''"));
            }
            ShellKind::Fish => {
                assert!(rendered.contains("\\'"));
                assert!(rendered.contains("\\\\"));
            }
        }

        let hook = render(arena, |out| render_shell_hook(shell, out));
        assert!(hook.contains("blaze env apply"));
    }

    // Invalid env var keys (including injection attempts and `PATH`) are rejected.
    assert!(is_valid_env_key("EDITOR"));
    assert!(is_valid_env_key("_BLAZE_1"));
    assert!(!is_valid_env_key("PATH"));
    for key in ["PROMPT2", "RPS1", "PSVAR", "periodic_functions", "BASH_REMATCH"] {
        assert!(!is_valid_env_key(key));
    }
    assert!(!is_valid_env_key("BAD;KEY"));
    assert!(!is_valid_env_key("1STARTS_WITH_DIGIT"));
    assert!(!is_valid_env_key(""));

    // Verify `render_shell_delta` emits clean shell commands for all 3 shells.
    let mut exports = ArenaGuard::new();
    let mut unsets = ArenaGuard::new();
    with alloc = arena.alloc() {
        exports.append(EnvVar { key: "SAFE_KEY", value: hostile }).expect("export");
        unsets.append("OLD_KEY").expect("unset");
    }
    let delta = crate::ShellDelta {
        cache_key: crate::EnvCacheKey::from_bytes([0x11; 32]),
        no_op: false,
        path_prepend: ArenaGuard::new(),
        path_remove: ArenaGuard::new(),
        exports,
        unsets,
    };
    for shell in [ShellKind::Bash, ShellKind::Zsh, ShellKind::Fish] {
        let script = render(arena, |out| render_shell_delta(&delta, shell, out));
        assert!(script.contains("SAFE_KEY"));
        assert!(script.contains("OLD_KEY"));
        assert!(script.contains("BLAZE_ENV_CACHE"));
    }
}

#[test]
fn loud_outdated_blaze_banner_triggers_on_stale_or_mismatch_and_silent_when_current() {
    let frame = test_frame();
    let arena = frame.arena();

    assert!(BlazeVersion::parse("0.2-dev").unwrap() < BlazeVersion::parse("0.20261203.0").unwrap());
    assert!(
        BlazeVersion::parse("0.20261202.0").unwrap() < BlazeVersion::parse("0.20261203.0").unwrap()
    );

    let cached = CachedLatestStable {
        version: "0.20261205.0",
        fetched_unix_secs: 1_000,
        ttl_secs: DEFAULT_STABLE_TTL_SECS,
    };

    // Round-trip `latest-stable.json` codec.
    let json = render(arena, |out| encode_latest_stable_json(&cached, out));
    let decoded = parse_latest_stable_json(json).expect("parse latest-stable.json");
    assert_eq!(decoded, cached);

    // 1. Outdated vs cached stable -> loud warning naming `blaze update`.
    let st1 = check_blaze_freshness("0.20261203.0", None, None, Some(&cached), 2_000);
    assert_eq!(
        st1,
        FreshnessStatus::OutdatedVsStable { running: "0.20261203.0", latest: "0.20261205.0" }
    );
    let banner = render(arena, |out| assert!(render_freshness_banner(&st1, false, out)));
    assert!(banner.contains("OUTDATED BLAZE"));
    assert!(banner.contains("blaze update"));

    // 2. Repo version mismatch takes highest priority and names `blaze env update`.
    let st2 = check_blaze_freshness(
        "0.20261205.0",
        Some("0.20261203.0"),
        None,
        Some(&cached),
        2_000,
    );
    assert_eq!(
        st2,
        FreshnessStatus::RepoVersionMismatch { running: "0.20261205.0", pinned: "0.20261203.0" }
    );
    let banner2 = render(arena, |out| assert!(render_freshness_banner(&st2, false, out)));
    assert!(banner2.contains("MISMATCH"));
    assert!(banner2.contains("blaze env update"));

    // 3. Behind global pin.
    let st3 = check_blaze_freshness(
        "0.20261203.0",
        None,
        Some("0.20261204.0"),
        Some(&cached),
        2_000,
    );
    assert_eq!(
        st3,
        FreshnessStatus::BehindGlobal { running: "0.20261203.0", pinned: "0.20261204.0" }
    );

    // 4. Current -> completely silent.
    let st4 = check_blaze_freshness(
        "0.20261205.0",
        Some("0.20261205.0"),
        Some("0.20261205.0"),
        Some(&cached),
        2_000,
    );
    assert_eq!(st4, FreshnessStatus::Current);
    let banner4 = render(arena, |out| assert!(!render_freshness_banner(&st4, false, out)));
    assert!(banner4.is_empty());

    // 5. Expired cache TTL does not falsely fire stale data.
    let st5 = check_blaze_freshness(
        "0.20261203.0",
        None,
        None,
        Some(&cached),
        1_000 + DEFAULT_STABLE_TTL_SECS + 1,
    );
    assert_eq!(st5, FreshnessStatus::Current);
}

#[test]
fn lockfile_canonical_round_trip_and_tampered_digest_refusal() {
    let frame = test_frame();
    let arena = frame.arena();

    let pkg = make_verified(
        "ripgrep",
        "14.1.0",
        HostPlatform::DarwinAarch64,
        b"rg-binary-bytes",
        CapProfile::ReadOnly,
        arena,
    );
    let sealed = make_lock_for_manifest(
        LayerKind::Repo,
        HostPlatform::DarwinAarch64,
        ManifestDigest::from_bytes(blaze_blake3::hash(b"manifest-roundtrip")),
        "0.20261203.0",
        b"blaze-binary-bytes",
        &[pkg.as_locked()],
        &[EnvVar { key: "MSG", value: "line1\nline2\\end" }],
        arena,
    );

    let encoded = encode_lock(&sealed, arena).expect("encode lock").as_str();
    let decoded = verify_and_decode_lock(encoded, arena).expect("decode lock");
    assert_eq!(decoded.lock_digest(), sealed.lock_digest());
    assert_eq!(decoded.lock(), sealed.lock());
    assert_eq!(decoded.lock().vars.as_slice()[0].value, "line1\nline2\\end");
    for name in ["../tool", "org/../tool", "/tool", "tools\\tool", "C:/tool"] {
        assert!(LockedPkg { name, ..pkg.as_locked() }.validate().is_err());
    }
    let empty_manifest = EnvLock {
        layer: LayerKind::Repo,
        manifest_digest: ManifestDigest::ZERO,
        blaze_pin: sealed.lock().blaze_pin,
        packages: ArenaGuard::new(),
        vars: ArenaGuard::new(),
    };
    assert!(VerifiedEnvLock::seal(empty_manifest, arena).is_err());

    // Tamper 1 byte in the body (`14.1.0` -> `14.1.1`) -> MUST fail with `TamperedLockDigest`.
    let idx = encoded.find("14.1.0").expect("version present");
    let broken_str = render(arena, |out| {
        out.put_str(&encoded[..idx]);
        out.put_str("14.1.1");
        out.put_str(&encoded[idx + 6..]);
    });

    let err = verify_and_decode_lock(broken_str, arena).expect_err("tampered lock refused");
    assert!(matches!(err, EnvError::TamperedLockDigest { .. }));
}

#[test]
fn update_planner_verifies_sha256_blake3_slsa_and_refuses_tampering() {
    let frame = test_frame();
    let arena = frame.arena();

    assert_eq!(HostPlatform::parse("aarch64-unknown-linux-musl"), None);
    assert_eq!(
        HostPlatform::parse(HostPlatform::LinuxAarch64.triple()),
        Some(HostPlatform::LinuxAarch64)
    );

    // Tampered raw bytes refused at `verify_artifact` (Rule 74).
    let good_bytes = b"authentic-blaze-binary";
    let bad_bytes = b"tampered-blaze-binary!";
    let cand = CandidateArtifact {
        name: "blaze",
        exact_version: "0.20261204.0",
        target: HostPlatform::DarwinAarch64,
        expected_blake3: ArtifactBlake3::from_bytes(blaze_blake3::hash(good_bytes)),
        expected_sha256: ArtifactSha256::from_bytes(blaze_sha256::digest(good_bytes)),
        slsa_attestation_digest: SlsaAttestationDigest::from_bytes(blaze_blake3::hash(b"slsa")),
        cap_manifest_digest: CapProfile::Workspace.default_manifest_digest(),
    };
    assert!(matches!(
        verify_artifact(&ArtifactVerifyInput { candidate: cand, raw_bytes: bad_bytes }, arena),
        Err(EnvError::DigestMismatch { what: "artifact BLAKE3", .. })
    ));

    // Missing SLSA attestation refused (Rule 74).
    let no_slsa = CandidateArtifact { slsa_attestation_digest: SlsaAttestationDigest::ZERO, ..cand };
    assert!(matches!(
        verify_artifact(&ArtifactVerifyInput { candidate: no_slsa, raw_bytes: good_bytes }, arena),
        Err(EnvError::MissingAttestation { .. })
    ));

    let no_cap = CandidateArtifact {
        cap_manifest_digest: CapProfile::Custom.default_manifest_digest(),
        ..cand
    };
    assert!(matches!(
        verify_artifact(&ArtifactVerifyInput { candidate: no_cap, raw_bytes: good_bytes }, arena),
        Err(EnvError::MissingAttestation { .. })
    ));

    // Valid update plan: Install -> Upgrade + Remove!
    let mut m1 = RepoEnv::new()
        .with_blaze("0.20261203.0")
        .with_pkg(arena, PkgSpec::attested("ripgrep", "14.0.0", HostPlatform::DarwinAarch64))
        .expect("pkg")
        .with_pkg(arena, PkgSpec::attested("fd", "9.0.0", HostPlatform::DarwinAarch64))
        .expect("pkg");
    m1.canonicalize();

    let b1 = make_verified("blaze", "0.20261203.0", HostPlatform::DarwinAarch64, b"b1", CapProfile::Workspace, arena);
    let rg1 = make_verified("ripgrep", "14.0.0", HostPlatform::DarwinAarch64, b"rg1", CapProfile::Workspace, arena);
    let fd1 = make_verified("fd", "9.0.0", HostPlatform::DarwinAarch64, b"fd1", CapProfile::Workspace, arena);

    let plan1 = plan_env_update(LayerKind::Repo, &m1, None, &b1, &[rg1, fd1], arena)
        .expect("initial plan");
    assert!(plan1.has_changes());
    assert_eq!(plan1.actions.len(), 3);

    // Second update: keep `ripgrep`, upgrade `blaze`, remove `fd`.
    let mut m2 = RepoEnv::new()
        .with_blaze("0.20261204.0")
        .with_pkg(arena, PkgSpec::attested("ripgrep", "14.0.0", HostPlatform::DarwinAarch64))
        .expect("pkg");
    m2.canonicalize();

    let b2 = make_verified("blaze", "0.20261204.0", HostPlatform::DarwinAarch64, b"b2", CapProfile::Workspace, arena);
    let plan2 = plan_env_update(
        LayerKind::Repo,
        &m2,
        Some(&plan1.next_lock),
        &b2,
        &[rg1],
        arena,
    )
    .expect("upgrade plan");

    assert!(plan2.actions.as_slice().iter().any(|a| matches!(
        a,
        UpdateAction::Upgrade { name: "blaze", from_version: "0.20261203.0", to_version: "0.20261204.0", .. }
    )));
    assert!(plan2.actions.as_slice().iter().any(|a| matches!(
        a,
        UpdateAction::Keep { name: "ripgrep", version: "14.0.0" }
    )));
    assert!(plan2.actions.as_slice().iter().any(|a| matches!(
        a,
        UpdateAction::Remove { name: "fd", old_version: "9.0.0" }
    )));
}

#[test]
fn standalone_home_spec_diffs_dotfiles_packages_blzcap_and_services() {
    let frame = test_frame();
    let arena = frame.arena();

    let src1 = r#"
        #[blaze::pure]
        pub fn home(host: Target) -> Home {
            Home::new()
                .blaze("0.20261203.0")
                .pkg(Pkg::attested("ripgrep", "14.1.0").cap("read-only"))
                .dotfile(".zshrc", "eval \"$(blaze env hook zsh)\"\n", 0o644)
                .dotfile(".gitconfig", "[user]\nname = Dev\n", 0o644)
                .shell("zsh")
                .shell("zsh")
                .service("blaze-sync", "/usr/local/bin/blaze-sync")
        }
    "#;
    let h1 = eval_home_source(src1, Target::DARWIN_AARCH64, PureEvalBudget::SHIPPED, arena)
        .expect("eval home v1");
    assert_eq!(h1.packages.len(), 1);
    assert_eq!(h1.packages.as_slice()[0].cap_profile, CapProfile::ReadOnly);
    assert_eq!(h1.dotfiles.len(), 2);
    assert_eq!(h1.shells.as_slice(), &[ShellKind::Zsh]);
    assert_eq!(h1.services.len(), 1);

    // Edit `.gitconfig`, remove `.zshrc`, keep `blaze-sync` unchanged (zero restart!).
    let src2 = r#"
        #[blaze::pure]
        pub fn home(host: Target) -> Home {
            Home::new()
                .blaze("0.20261203.0")
                .pkg(Pkg::attested("ripgrep", "14.1.0").cap("read-only"))
                .dotfile(".gitconfig", "[user]\nname = Andrew\n", 0o644)
                .shell("zsh")
                .service("blaze-sync", "/usr/local/bin/blaze-sync")
        }
    "#;
    let h2 = eval_home_source(src2, Target::DARWIN_AARCH64, PureEvalBudget::SHIPPED, arena)
        .expect("eval home v2");

    let diff = diff_home_specs(HostPlatform::DarwinAarch64, Some(&h1), &h2, arena)
        .expect("diff home");
    assert!(!diff.is_noop());
    assert!(diff
        .dotfiles
        .as_slice()
        .iter()
        .any(|d| matches!(d, DotfileChange::Write { rel_path: ".gitconfig", .. })));
    assert!(diff
        .dotfiles
        .as_slice()
        .iter()
        .any(|d| matches!(d, DotfileChange::Remove { rel_path: ".zshrc" })));
    // Unchanged service MUST NOT be restarted!
    assert!(diff.services.is_empty());
}

#[test]
fn unified_system_spec_across_darwin_linux_and_bare_metal_blaze_os() {
    let frame = test_frame();
    let arena = frame.arena();

    // 1. DarwinAarch64 (`nix-darwin` replacement) with embedded `HomeSpec`.
    let darwin_src = r#"
        #[blaze::pure]
        pub fn system(host: Target) -> System {
            System::new(host)
                .hostname("mac-studio")
                .blaze("0.20261203.0")
                .darwin_default("com.apple.dock", "autohide", "true")
                .service("com.blaze.store", "/opt/blaze/bin/blaze-store")
                .home(
                    Home::new()
                        .dotfile(".zshrc", "eval \"$(blaze env hook zsh)\"\n", 0o644)
                        .shell("zsh")
                )
        }
    "#;
    let darwin = eval_system_source(
        darwin_src,
        Target::DARWIN_AARCH64,
        PureEvalBudget::SHIPPED,
        arena,
    )
    .expect("eval darwin system");
    assert_eq!(darwin.platform, HostPlatform::DarwinAarch64);
    assert_eq!(darwin.hostname, "mac-studio");
    assert_eq!(darwin.darwin_defaults.len(), 1);
    assert!(darwin.embedded_home.is_some());

    let darwin_plan = diff_system_specs(None, &darwin, arena).expect("darwin initial plan");
    assert_eq!(darwin_plan.darwin_defaults.len(), 1);
    assert_eq!(darwin_plan.dotfiles.len(), 1);
    assert_eq!(darwin_plan.services.len(), 1);

    // 2. LinuxAarch64 (`NixOS` replacement): io_uring + UDP + mlx5 sysctls + IXTP01 firewall.
    let linux_src = r#"
        #[blaze::pure]
        pub fn system(host: Target) -> System {
            System::new(host)
                .hostname("ix-node-01")
                .blaze("0.20261203.0")
                .sysctl("net.core.rmem_max", "67108864")
                .sysctl("kernel.io_uring_disabled", "0")
                .firewall_port(4433, "ixtp")
                .firewall_port(4433, "ixtp")
                .service("ix-compute", "/nix/blaze/bin/ix-compute")
        }
    "#;
    let linux = eval_system_source(
        linux_src,
        Target::LINUX_AARCH64,
        PureEvalBudget::SHIPPED,
        arena,
    )
    .expect("eval linux system");
    assert_eq!(linux.platform, HostPlatform::LinuxAarch64);
    assert_eq!(linux.linux_sysctls.len(), 2);
    assert_eq!(
        linux.firewall_ports.as_slice(),
        &[FirewallPortSpec { port: 4433, proto_udp: true, allow_ixtp: true }]
    );

    let linux_plan = diff_system_specs(None, &linux, arena).expect("linux plan");
    assert_eq!(linux_plan.linux_sysctls.len(), 2);
    assert_eq!(
        linux_plan.firewall.as_slice(),
        &[FirewallChange::Allow(FirewallPortSpec {
            port: 4433,
            proto_udp: true,
            allow_ixtp: true
        })]
    );

    // 3. BlazeOsBareMetalAarch64: single bootable content-addressed AArch64 unikernel/OS image.
    let bare_src = r#"
        #[blaze::pure]
        pub fn system(host: Target) -> System {
            System::new(host)
                .hostname("blaze-metal-01")
                .blaze("0.20261203.0")
                .bare_metal("mlx5-aarch64", "nvme0n1:/cas")
                .firewall_port(4433, "ixtp")
                .service("ix-hypervisor", "/cas/bin/ix-hv")
        }
    "#;
    let bare = eval_system_source(
        bare_src,
        Target::BLAZE_OS_BAREMETAL_AARCH64,
        PureEvalBudget::SHIPPED,
        arena,
    )
    .expect("eval bare-metal blazeOS");
    assert_eq!(bare.platform, HostPlatform::BlazeOsBareMetalAarch64);
    assert_eq!(
        bare.bare_metal,
        Some(BareMetalSpec {
            nic_driver: "mlx5-aarch64",
            nvme_cas_mount: "nvme0n1:/cas",
            cap_root_policy: CapProfile::ReadOnly,
        })
    );
    let bare_plan = diff_system_specs(None, &bare, arena).expect("bare-metal plan");
    assert!(bare_plan.bare_metal_changed);
}

#[test]
fn switch_rejects_each_changed_identity_field_before_lock_validation() {
    let frame = test_frame();
    let arena = frame.arena();
    let platform = HostPlatform::DarwinAarch64;
    let system = SystemSpec::new(platform).with_blaze("1");
    let lock = make_lock_for_manifest(
        LayerKind::System, platform, system.manifest_digest(), "1", b"blaze", &[], &[], arena,
    );
    let plan = || diff_system_specs(None, &system, arena).expect("system plan");
    VerifiedSwitch::verify(plan(), &lock).expect("unchanged target");
    let reject = |changed| {
        assert!(matches!(
            VerifiedSwitch::verify(changed, &lock),
            Err(EnvError::InvalidLedger { what: "switch identity changed after diff" })
        ));
    };
    let mut changed = plan();
    changed.layer = LayerKind::Home;
    reject(changed);
    let mut changed = plan();
    changed.platform = HostPlatform::LinuxAarch64;
    reject(changed);
    let mut changed = plan();
    changed.target_system_blake3 = crate::SystemDigest::ZERO;
    reject(changed);
    let mut changed = plan();
    changed.target_services_hash = Digest32::from_bytes([1; 32]);
    reject(changed);
    let mut changed = plan();
    changed.target_dotfiles_hash = Digest32::from_bytes([2; 32]);
    reject(changed);
    let mut changed = plan();
    changed.bare_metal_changed = true;
    reject(changed);
    let other = SystemSpec::new(platform)
        .with_firewall_port(arena, FirewallPortSpec { port: 443, proto_udp: false, allow_ixtp: false })
        .expect("firewall rule");
    let mut changed = plan();
    changed.firewall = diff_system_specs(None, &other, arena).expect("other plan").firewall;
    reject(changed);
}

#[test]
fn package_sharing_cannot_hide_duplicates_or_conflicting_requirements() {
    let frame = test_frame();
    let arena = frame.arena();
    let platform = HostPlatform::DarwinAarch64;
    let pkg = PkgSpec::attested("fd", "9", platform);
    let system = SystemSpec::new(platform)
        .with_pkg(arena, pkg).expect("system package")
        .with_pkg(arena, pkg).expect("duplicate system package");
    assert!(matches!(diff_system_specs(None, &system, arena), Err(EnvError::InvalidLedger { .. })));
    let system = system.with_home(crate::HomeSpec::new());
    assert!(matches!(diff_system_specs(None, &system, arena), Err(EnvError::InvalidLedger { .. })));

    let home = crate::HomeSpec::new()
        .with_pkg(arena, pkg).expect("home package")
        .with_pkg(arena, pkg).expect("duplicate home package");
    assert!(matches!(diff_home_specs(platform, None, &home, arena), Err(EnvError::InvalidLedger { .. })));
    let system = SystemSpec::new(platform).with_home(home);
    assert!(matches!(diff_system_specs(None, &system, arena), Err(EnvError::InvalidLedger { .. })));

    let home = crate::HomeSpec::new()
        .with_pkg(arena, PkgSpec::attested("fd", "10", platform)).expect("different home version");
    let system = SystemSpec::new(platform).with_blaze("1")
        .with_pkg(arena, pkg).expect("system package")
        .with_home(home);
    let fd = make_verified("fd", "9", platform, b"fd", CapProfile::Workspace, arena).as_locked();
    let lock = make_lock_for_manifest(
        LayerKind::System, platform, system.manifest_digest(), "1", b"blaze", &[fd], &[], arena,
    );
    let plan = diff_system_specs(None, &system, arena).expect("composed requirements");
    assert!(matches!(
        VerifiedSwitch::verify(plan, &lock),
        Err(EnvError::MalformedWireLine { what: "manifest and lock row counts differ", .. })
    ));
}

#[test]
fn switch_checks_lock_rows_even_when_the_manifest_digest_matches() {
    let frame = test_frame();
    let arena = frame.arena();
    let platform = HostPlatform::DarwinAarch64;
    let pkg = PkgSpec::attested("fd", "9", platform);
    let home = crate::HomeSpec::new()
        .with_blaze("1")
        .with_pkg(arena, pkg).expect("home package")
        .with_var(arena, "EDITOR", "zed").expect("home variable");
    let fd = make_verified("fd", "9", platform, b"fd", CapProfile::Workspace, arena).as_locked();
    let vars = home.vars.as_slice();
    let wrong = [EnvVar { key: "EDITOR", value: "vim" }];
    let pkgs = [fd];
    for (version, packages, values) in [
        ("2", &pkgs[..], vars),
        ("1", &[][..], vars),
        ("1", &pkgs[..], &wrong[..]),
    ] {
        let lock = make_lock_for_manifest(
            LayerKind::Home, platform, home.manifest_digest(), version, b"blaze",
            packages, values, arena,
        );
        let plan = diff_home_specs(platform, None, &home, arena).expect("home plan");
        assert!(VerifiedSwitch::verify(plan, &lock).is_err());
    }
    let system = SystemSpec::new(platform)
        .with_pkg(arena, pkg).expect("system package")
        .with_home(home);
    let lock = make_lock_for_manifest(
        LayerKind::System, platform, system.manifest_digest(), "1", b"blaze",
        &pkgs, &[EnvVar { key: "EDITOR", value: "zed" }], arena,
    );
    let plan = diff_system_specs(None, &system, arena).expect("system plan");
    VerifiedSwitch::verify(plan, &lock).expect("one lock row for the shared package");
}

#[test]
fn atomic_generation_switch_and_o1_rollback_with_unverified_abort() {
    let frame = test_frame();
    let arena = frame.arena();

    let mut s1 = SystemSpec::new(HostPlatform::DarwinAarch64)
        .with_hostname("dev-mac")
        .with_blaze("0.20261203.0")
        .with_darwin_default(
            arena,
            DarwinDefaultSpec { domain: "com.apple.dock", key: "autohide", value: "true" },
        )
        .expect("default")
        .with_service(
            arena,
            ServiceSpec {
                name: "blaze-store",
                exec_path: "/opt/blaze/store-v1",
                args_hash: Digest32::from_bytes(blaze_blake3::hash(b"v1")),
                cap_profile: CapProfile::Full,
                auto_start: true,
            },
        )
        .expect("svc");
    s1.canonicalize();

    let lock1 = make_lock_for_manifest(
        LayerKind::System,
        s1.platform,
        s1.manifest_digest(),
        "0.20261203.0",
        b"blaze-sys-v1",
        &[],
        &[],
        arena,
    );
    let plan1 = diff_system_specs(None, &s1, arena).expect("plan1");
    let verified1 = VerifiedSwitch::verify(plan1, &lock1).expect("verify gen 1");

    let mut ledger = GenerationLedger::new();
    let gen1 = ledger.commit_switch(arena, &verified1).expect("commit gen 1");
    assert_eq!(gen1.gen_id, GenerationId(1));
    assert_eq!(gen1.parent_gen, None);
    assert_eq!(ledger.current_id(), Some(GenerationId(1)));

    let home = crate::HomeSpec::new().with_blaze("1");
    let home_lock = make_lock_for_manifest(
        LayerKind::Home, s1.platform, home.manifest_digest(), "1", b"blaze", &[], &[], arena,
    );
    let home_plan = diff_home_specs(s1.platform, None, &home, arena).expect("home plan");
    let home_switch = VerifiedSwitch::verify(home_plan, &home_lock).expect("home switch");
    assert!(ledger.commit_switch(arena, &home_switch).is_err());
    assert_eq!(ledger.current_record(), Some(gen1));
    assert_eq!(ledger.records().len(), 1);

    // Edit system spec for generation 2.
    let mut s2 = SystemSpec::new(HostPlatform::DarwinAarch64)
        .with_hostname("dev-mac")
        .with_blaze("0.20261204.0")
        .with_darwin_default(
            arena,
            DarwinDefaultSpec { domain: "com.apple.dock", key: "autohide", value: "false" },
        )
        .expect("default")
        .with_service(
            arena,
            ServiceSpec {
                name: "blaze-store",
                exec_path: "/opt/blaze/store-v2",
                args_hash: Digest32::from_bytes(blaze_blake3::hash(b"v2")),
                cap_profile: CapProfile::Full,
                auto_start: true,
            },
        )
        .expect("svc");
    s2.canonicalize();

    // Unverified/stale lockfile for `s2` MUST abort BEFORE flipping `ledger.current`!
    let plan2_bad = diff_system_specs(Some(&s1), &s2, arena).expect("plan2_bad");
    assert!(matches!(
        VerifiedSwitch::verify(plan2_bad, &lock1),
        Err(EnvError::StaleRepoLockfile { .. })
    ));
    assert_eq!(ledger.current_id(), Some(GenerationId(1)));

    // Properly locked `s2` commits cleanly as generation 2.
    let lock2 = make_lock_for_manifest(
        LayerKind::System,
        s2.platform,
        s2.manifest_digest(),
        "0.20261204.0",
        b"blaze-sys-v2",
        &[],
        &[],
        arena,
    );
    let plan2 = diff_system_specs(Some(&s1), &s2, arena).expect("plan2");
    assert!(plan2
        .darwin_defaults
        .as_slice()
        .contains(&DefaultChange::Set {
            domain: "com.apple.dock",
            key: "autohide",
            value: "false"
        }));
    assert!(plan2.services.as_slice().contains(&ServiceChange::Reload {
        name: "blaze-store",
        exec_path: "/opt/blaze/store-v2"
    }));
    let verified2 = VerifiedSwitch::verify(plan2, &lock2).expect("verify gen 2");
    let gen2 = ledger.commit_switch(arena, &verified2).expect("commit gen 2");
    assert_eq!(gen2.gen_id, GenerationId(2));
    assert_eq!(gen2.parent_gen, Some(GenerationId(1)));
    assert_eq!(ledger.current_id(), Some(GenerationId(2)));

    // Instant O(1) rollback restores byte-identical generation 1 state!
    let rolled = ledger.rollback(None).expect("rollback to parent gen 1");
    assert_eq!(rolled, gen1);
    assert_eq!(ledger.current_id(), Some(GenerationId(1)));

    // Persisted `BLZGEN01` ledger round-trip + tamper refusal.
    let encoded = encode_ledger(&ledger, arena).expect("encode ledger");
    let decoded = decode_ledger(encoded.as_str(), arena).expect("decode ledger");
    assert_eq!(decoded, ledger);

    let raw = encoded.as_str();
    let idx = raw.find("current=1").expect("current=1");
    let mut bad_ledger = LinearGuard::new(String::new(), String::drop_in_bump);
    with alloc = arena.alloc() {
        bad_ledger.push_str(&raw[..idx]);
        bad_ledger.push_str("current=2");
        bad_ledger.push_str(&raw[idx + 9..]);
    }
    assert!(matches!(
        decode_ledger(bad_ledger.as_str(), arena),
        Err(EnvError::InvalidLedger { .. })
    ));
}

fn run_env_dst_case(tape: &Tape) -> Result<(), Broke> {
    let frame = test_frame();
    let arena = frame.arena();
    let failure = |context: &str, error: EnvError| {
        Broke::oracle(render(arena, |out| {
            out.put_str(context);
            out.put_str(": ");
            error.show(out);
        }))
    };

    let steps = tape.below(12, "steps") + 2;
    let mut ledger = GenerationLedger::new();
    let mut prev_sys: Option<SystemSpec<'_>> = None;

    let hostnames = ["node-a", "node-b", "node-c"];
    let versions = ["0.20261201.0", "0.20261202.0", "0.20261203.0", "0.20261204.0"];
    let platforms = [
        HostPlatform::DarwinAarch64,
        HostPlatform::LinuxAarch64,
        HostPlatform::BlazeOsBareMetalAarch64,
    ];

    for _ in 0..steps {
        let op = tape.below(4, "op");
        match op {
            // 0 | 1: Switch to a new verified generation.
            0 | 1 => {
                let plat = platforms[tape.index(platforms.len(), "platform")];
                let host = hostnames[tape.index(hostnames.len(), "host")];
                let ver = versions[tape.index(versions.len(), "ver")];
                let mut sys = SystemSpec::new(plat).with_hostname(host).with_blaze(ver);
                if plat.is_linux() {
                    sys = sys
                        .with_sysctl(
                            arena,
                            SysctlSpec { key: "net.core.rmem_max", value: "67108864" },
                        )
                        .map_err(|error| failure("sysctl alloc failed", error))?;
                }
                sys.canonicalize();
                let lock = make_lock_for_manifest(
                    LayerKind::System,
                    plat,
                    sys.manifest_digest(),
                    ver,
                    ver.as_bytes(),
                    &[],
                    &[],
                    arena,
                );
                // Lockfile encode/decode round-trip invariant.
                let encoded_lock = encode_lock(&lock, arena)
                    .map_err(|error| failure("encode lock failed", error))?
                    .as_str();
                let decoded_lock = verify_and_decode_lock(encoded_lock, arena)
                    .map_err(|error| failure("decode lock failed", error))?;
                if decoded_lock.lock_digest() != lock.lock_digest() {
                    return Err(Broke::oracle("lock digest mismatch after round-trip"));
                }

                let plan = diff_system_specs(prev_sys.as_ref(), &sys, arena)
                    .map_err(|error| failure("diff_system_specs failed", error))?;
                let verified = VerifiedSwitch::verify(plan, &decoded_lock)
                    .map_err(|error| failure("VerifiedSwitch rejected matching lock", error))?;
                let rec = ledger
                    .commit_switch(arena, &verified)
                    .map_err(|error| failure("commit_switch failed", error))?;
                if ledger.current_id() != Some(rec.gen_id) {
                    return Err(Broke::oracle("current_id did not flip atomically"));
                }
                prev_sys = Some(sys);
            }
            // 2: Roll back to an existing generation and verify exact state match.
            2 => {
                let count = ledger.records().len();
                if count >= 2 {
                    let pick_idx = tape.index(count, "rollback_idx");
                    let target = ledger.records()[pick_idx];
                    let rolled = ledger
                        .rollback(Some(target.gen_id))
                        .map_err(|error| failure("rollback to existing generation failed", error))?;
                    if rolled != target || ledger.current_id() != Some(target.gen_id) {
                        return Err(Broke::oracle("rollback did not restore exact generation"));
                    }
                }
            }
            // 3: Ledger wire round-trip invariant.
            _ => {
                let wire = encode_ledger(&ledger, arena)
                    .map_err(|error| failure("encode_ledger failed", error))?;
                let decoded = decode_ledger(wire.as_str(), arena)
                    .map_err(|error| failure("decode_ledger failed", error))?;
                if decoded != ledger {
                    return Err(Broke::oracle("ledger round-trip mismatch"));
                }
            }
        }
    }

    Ok(())
}

#[test]
fn sim_dst_generations_lockfile_and_direnv_invariants() {
    check(Config::cases(200), run_env_dst_case);
}
