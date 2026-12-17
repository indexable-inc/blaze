//! Unit tests, 256-seed monotone-attenuation DST, and planted-bug controls for `blaze-cap`.
//!
//! Every test runs under [`blaze_own::testing::Counting`] inside [`BrandedAlloc::scope`] and
//! asserts zero leaked allocations (`erased.inner().assert_empty()`).

#![blaze::sans_io]

use blaze_own::testing::{Counting, FailAt, TestHeap};
use blaze_own::{Alloc, BrandedAlloc, Erased, FixedString, LinearGuard};
use blaze_sim::{Broke, Config, Tape, Verdict, broke, check, search};
use blaze_text::Show;

use crate::{CAP_DOMAIN_BITS, CapSet};
use crate::attenuate::{
    CapabilityBroker, CrateCapabilityTable, CrateId, DenyReason, write_cap_denied,
};
use crate::manifest::{
    BLZCAP_MAGIC, ManifestError, decode_blzcap, decode_blzcap_planted, encode_blzcap,
};
use crate::os_profile::{
    LANDLOCK_ABI_VERSION, LANDLOCK_ACCESS_FS_READ_FILE, LANDLOCK_ACCESS_FS_WRITE_FILE,
    LANDLOCK_ACCESS_NET_CONNECT_TCP, synthesize_linux_landlock, synthesize_macos_seatbelt,
    write_landlock_plan,
};
use crate::plant::CapPlant;
use crate::policy::{
    CapabilityPolicy, CidrV4, EnvRule, FixedHost, FsAccess, FsRule, HostPattern, NetKind, NetRule,
    PortRange, ProcRule, ResourceLimits, SensitivePathKind, path_matches_prefix,
    path_matches_prefix_planted,
};

/// Unwraps a `Result<T, E>` without requiring `E: core::fmt::Debug` (zero `core::fmt`) and
/// preserving linear `T` values without dropping them through a non-linear generic.
#[track_caller]
pub(crate) fn ok<T, E: Show>(#[blaze::consumes] res: Result<T, E>) -> T {
    match res {
        Ok(v) => v,
        Err(e) => {
            let mut msg = FixedString::<256>::new();
            Show::show(&e, &mut msg);
            panic!("unexpected Err: {}", msg.as_str());
        }
    }
}

/// Unwraps an expected `Err(E)` without requiring `T: core::fmt::Debug` (for non-linear `T`).
#[track_caller]
fn must_err<T, E>(res: Result<T, E>) -> E {
    match res {
        Ok(_) => panic!("expected Err, got Ok"),
        Err(e) => e,
    }
}

/// Unwraps an expected `Err(E)` when `T` is a linear type (`DropWith`), consuming `Ok(v)` via
/// `free(alloc)` before panicking so linear checking passes cleanly.
#[track_caller]
fn must_err_manifest<'id, 'a>(
    res: Result<crate::manifest::VerifiedCapManifest<'id>, ManifestError>,
    alloc: &BrandedAlloc<'id, Alloc<'a>>,
) -> ManifestError {
    match res {
        Ok(v) => {
            v.free(alloc);
            panic!("expected Err, got Ok");
        }
        Err(e) => e,
    }
}

/// Runs `f` with a leak-checked [`Counting`] allocator wrapped in [`Erased`] + [`BrandedAlloc`],
/// asserting zero leaked blocks on exit.
pub(crate) fn run_leak_checked<R>(f: impl for<'id, 'a> FnOnce(&BrandedAlloc<'id, Alloc<'a>>) -> R) -> R {
    let erased = Erased::new(Counting::new(TestHeap));
    let out = BrandedAlloc::scope(Alloc::of(&erased), f);
    erased.inner().assert_empty();
    out
}

#[test]
fn ctfe_allows_only_arena_allocation() {
    for caps in [CapSet::NONE, CapSet::ALLOC] {
        assert!(caps.is_ctfe_eligible());
        assert!(caps.ctfe_blocking_caps() == CapSet::NONE);
    }
    for domain in [
        CapSet::FS, CapSet::NET, CapSet::ENV, CapSet::PROC, CapSet::STDIO, CapSet::CLOCK, CapSet::RNG,
    ] {
        for caps in [domain, domain.union(CapSet::ALLOC)] {
            assert!(!caps.is_ctfe_eligible());
            assert!(caps.ctfe_blocking_caps() == domain);
        }
    }
    let io = CapSet::FS.union(CapSet::NET);
    assert!(io.union(CapSet::ALLOC).ctfe_blocking_caps() == io);
    assert!(CapSet::ALL.ctfe_blocking_caps() == CapSet::CTFE_FORBIDDEN);
    for bits in 0..=CapSet::ALL.bits() {
        let caps = CapSet::from_bits(bits);
        assert!(caps.is_ctfe_eligible() == (caps == CapSet::NONE || caps == CapSet::ALLOC));
        assert!(caps.is_ctfe_eligible() == caps.ctfe_blocking_caps().is_empty());
        assert!(caps.ctfe_blocking_caps() == caps.difference(CapSet::ALLOC));
    }
}

#[test]
fn using_domains_have_stable_bits_names_and_spelling() {
    let names = ["Alloc", "Fs", "Net", "Env", "Proc", "Stdio", "Clock", "Rng"];
    assert!(CAP_DOMAIN_BITS == names.len());
    let mut all = CapSet::default();
    assert!(all.is_empty());
    for (i, ((name, domain), pascal)) in CapSet::DOMAINS.into_iter().zip(names).enumerate() {
        assert!(domain.bits() == 1u16 << i);
        assert!(CapSet::from_name(name) == Some(domain));
        assert!(CapSet::from_name(pascal) == Some(domain));
        assert!(all.intersection(domain).is_empty());
        all = all.union(domain);
        assert!(all.contains(domain) && domain.is_subset_of(all));
        assert!(!all.difference(domain).contains(domain));
    }
    assert!(all == CapSet::ALL && CapSet::from_bits(u16::MAX) == all);
    for invalid in ["FS", "Net ", "panic", ""] {
        assert!(CapSet::from_name(invalid).is_none());
    }
    for (caps, expected) in [
        (CapSet::NONE, "using {}"),
        (CapSet::NET.union(CapSet::ALLOC).union(CapSet::FS), "using {alloc, fs, net}"),
        (all, "using {alloc, fs, net, env, proc, stdio, clock, rng}"),
    ] {
        let mut rendered = FixedString::<64>::new();
        caps.show(&mut rendered);
        assert!(rendered.as_str() == expected);
    }
}

#[test]
fn standalone_using_policy_budgets_do_not_invent_rules() {
    run_leak_checked(|alloc| {
        let pure = ResourceLimits::pure_dependency();
        let dev = ResourceLimits::workspace_dev_default();
        let rules = CapSet::FS.union(CapSet::NET).union(CapSet::ENV).union(CapSet::PROC);
        let fds = CapSet::FS.union(CapSet::NET).union(CapSet::PROC).union(CapSet::STDIO);
        for bits in 0..=CapSet::ALL.bits() {
            let caps = CapSet::from_bits(bits);
            let mut policy = LinearGuard::new(CapabilityPolicy::for_caps(caps), |p| p.free(alloc));
            assert!(!policy.allow_all && policy.enforce_builtin_denies);
            assert!(policy.limits.max_fuel == pure.max_fuel);
            let memory = if caps.contains(CapSet::ALLOC) { dev } else { pure };
            let files = if caps.intersection(fds).is_empty() { pure } else { dev };
            assert!(policy.limits.max_memory_bytes == memory.max_memory_bytes);
            assert!(policy.limits.max_open_fds == files.max_open_fds);
            // Even the pure budget has positive sandbox memory.
            let granted = caps.difference(rules).union(CapSet::ALLOC);
            assert!(policy.granted_caps() == granted);
            assert!(policy.permits_caps(granted).is_ok());
            assert!(policy.permits_caps(CapSet::ALL) == Err(CapSet::ALL.difference(granted)));
            policy.limits.max_memory_bytes = 0;
            assert!(policy.permits_caps(CapSet::ALLOC) == Err(CapSet::ALLOC));
        }
    });
}

#[test]
fn using_attenuation_filters_rules_and_preserves_denials() {
    run_leak_checked(|alloc| {
        let mut parent = LinearGuard::new(CapabilityPolicy::allow_all(), |p| p.free(alloc));
        assert!(parent.granted_caps() == CapSet::ALL);
        parent.limits = ResourceLimits { max_memory_bytes: 0, max_fuel: 17, max_open_fds: 2 };
        ok(parent.allow_fs(ok(FsRule::new(FsAccess::Read, "/app")), alloc));
        ok(parent.allow_net(
            NetRule::new(NetKind::Connect, HostPattern::LoopbackOnly, PortRange::any()),
            alloc,
        ));
        ok(parent.allow_env(ok(EnvRule::new("TERM")), alloc));
        ok(parent.allow_proc(ok(ProcRule::new("git")), alloc));
        ok(parent.deny_fs(ok(FsRule::new(FsAccess::Read, "/app/private")), alloc));
        ok(parent.deny_net(
            NetRule::new(NetKind::Connect, HostPattern::LoopbackOnly, PortRange::single(80)),
            alloc,
        ));
        ok(parent.deny_env(ok(EnvRule::new("TOKEN")), alloc));
        ok(parent.deny_proc(ok(ProcRule::new("sh")), alloc));
        for (_, domain) in CapSet::DOMAINS {
            let child =
                LinearGuard::new(ok(parent.attenuate_to_caps(domain, alloc)), |p| p.free(alloc));
            assert!(!child.allow_all);
            assert!(child.granted_caps() == domain.difference(CapSet::ALLOC));
            let limits = CapabilityPolicy::limits_for_caps(domain);
            assert!(child.limits == limits.attenuate(parent.limits));
            assert!(child.fs_deny.as_slice() == parent.fs_deny.as_slice());
            assert!(child.net_deny.as_slice() == parent.net_deny.as_slice());
            assert!(child.env_deny.as_slice() == parent.env_deny.as_slice());
            assert!(child.proc_deny.as_slice() == parent.proc_deny.as_slice());
            let fs = child.evaluate_fs(FsAccess::Read, "/app/data", CapPlant::None);
            let net = child.evaluate_net(NetKind::Connect, "127.0.0.1", 81, CapPlant::None);
            assert!(fs.is_ok() == (domain == CapSet::FS));
            assert!(net.is_ok() == (domain == CapSet::NET));
            assert!(child.evaluate_env("TERM").is_ok() == (domain == CapSet::ENV));
            assert!(child.evaluate_proc("git").is_ok() == (domain == CapSet::PROC));
        }
        parent.allow_stdio = false;
        parent.allow_monotonic_clock = false;
        parent.allow_deterministic_rng = false;
        let child =
            LinearGuard::new(ok(parent.attenuate_to_caps(CapSet::ALL, alloc)), |p| p.free(alloc));
        let rules = CapSet::FS.union(CapSet::NET).union(CapSet::ENV).union(CapSet::PROC);
        assert!(child.granted_caps() == rules);
    });
}

#[test]
fn empty_attenuation_never_allocates_and_partial_copies_free_on_failure() {
    let erased = Erased::new(FailAt::never(Counting::new(TestHeap)));
    let faults = erased.inner();
    BrandedAlloc::scope(Alloc::of(&erased), |alloc| {
        let mut parent = LinearGuard::new(
            ok(CapabilityPolicy::workspace_dev_default("/app", alloc)),
            |p| p.free(alloc),
        );
        ok(parent.deny_proc(ok(ProcRule::new("sh")), alloc));
        parent.limits.max_fuel = 1;
        let start = faults.seen();
        let pure = ok(parent.attenuate_to_caps(CapSet::NONE, alloc));
        assert!(pure.limits == ResourceLimits::pure_dependency().attenuate(parent.limits));
        assert!(pure.granted_caps() == CapSet::ALLOC && pure.proc_deny.is_empty());
        pure.free(alloc);
        assert!(faults.seen() == start);

        ok(parent.attenuate_to_caps(CapSet::ALL, alloc)).free(alloc);
        let copies = faults.seen() - start;
        assert!(copies > 1);
        for offset in 0..copies {
            faults.fail_at(faults.seen() + offset);
            match parent.attenuate_to_caps(CapSet::ALL, alloc) {
                Err(crate::policy::CapError::Alloc(_)) => {}
                Err(e) => {
                    let mut message = FixedString::<128>::new();
                    e.show(&mut message);
                    panic!("unexpected error: {}", message.as_str());
                }
                Ok(child) => {
                    child.free(alloc);
                    panic!("allocation failure ignored");
                }
            }
        }
    });
    faults.inner().assert_empty();
}

#[test]
fn fs_segment_boundary_traversal_and_sensitive_paths() {
    run_leak_checked(|alloc| {
        let mut policy = LinearGuard::new(
            ok(CapabilityPolicy::workspace_dev_default("/app/data", alloc)),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        // Explicit deny on `/app/data/private` (deny beats allow).
        ok(policy.deny_fs(ok(FsRule::new(FsAccess::ReadWrite, "/app/data/private")), alloc));

        let cloned = ok(policy.try_clone_in(alloc));
        let table = match CrateCapabilityTable::new(CrateId::ROOT, "main", cloned) {
            Ok(t) => t,
            Err((p, _)) => {
                p.free(alloc);
                panic!("failed to build CrateCapabilityTable");
            }
        };
        let mut broker = LinearGuard::new(CapabilityBroker::new(table), |b: CapabilityBroker<'_>| {
            b.free(alloc);
        });

        // Allowed inside `/app/data`.
        assert!(broker.check_fs(CrateId::ROOT, FsAccess::Read, "/app/data").is_ok());
        assert!(broker.check_fs(CrateId::ROOT, FsAccess::ReadWrite, "/app/data/sub/ok.txt").is_ok());

        // Strict segment-boundary check: `/app/data` NEVER matches `/app/data-secret` or `/app/data2`!
        let err_sibling =
            must_err(broker.check_fs(CrateId::ROOT, FsAccess::Read, "/app/data-secret"));
        assert!(err_sibling.reason == DenyReason::NotAllowed);
        let err_sibling2 =
            must_err(broker.check_fs(CrateId::ROOT, FsAccess::Read, "/app/data2/file"));
        assert!(err_sibling2.reason == DenyReason::NotAllowed);

        // Traversal and non-canonical paths refused loudly.
        let err_dotdot =
            must_err(broker.check_fs(CrateId::ROOT, FsAccess::Read, "/app/data/../etc/passwd"));
        assert!(err_dotdot.reason == DenyReason::NonCanonicalPath);
        let err_rel = must_err(broker.check_fs(CrateId::ROOT, FsAccess::Read, "relative/path"));
        assert!(err_rel.reason == DenyReason::NonCanonicalPath);
        let err_double = must_err(broker.check_fs(CrateId::ROOT, FsAccess::Read, "/app/data//x"));
        assert!(err_double.reason == DenyReason::NonCanonicalPath);

        // Explicit deny beats allow.
        let err_deny =
            must_err(broker.check_fs(CrateId::ROOT, FsAccess::Read, "/app/data/private/secret.txt"));
        assert!(err_deny.reason == DenyReason::ExplicitDenyRule);

        // Built-in sensitive paths denied even inside workspace_root!
        let err_env = must_err(broker.check_fs(CrateId::ROOT, FsAccess::Read, "/app/data/.env"));
        assert!(err_env.reason == DenyReason::SensitivePathDenied(SensitivePathKind::DotEnv));
        let err_env_local =
            must_err(broker.check_fs(CrateId::ROOT, FsAccess::Read, "/app/data/.env.production"));
        assert!(err_env_local.reason == DenyReason::SensitivePathDenied(SensitivePathKind::DotEnv));

        // Even if `/` were explicitly allowed, built-in sensitive paths stay blocked.
        let mut root_allowed = LinearGuard::new(
            CapabilityPolicy::remote_run_default(),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        ok(root_allowed.allow_fs(ok(FsRule::new(FsAccess::ReadWrite, "/")), alloc));
        let t2 = match CrateCapabilityTable::new(
            CrateId::ROOT,
            "main",
            ok(root_allowed.try_clone_in(alloc)),
        ) {
            Ok(t) => t,
            Err((p, _)) => {
                p.free(alloc);
                panic!("failed to build t2");
            }
        };
        let mut b2 = LinearGuard::new(CapabilityBroker::new(t2), |b: CapabilityBroker<'_>| {
            b.free(alloc);
        });
        assert!(
            must_err(b2.check_fs(CrateId::ROOT, FsAccess::Read, "/Users/alice/.ssh/id_ed25519"))
                .reason
                == DenyReason::SensitivePathDenied(SensitivePathKind::SshCredentials)
        );
        assert!(
            must_err(b2.check_fs(CrateId::ROOT, FsAccess::Read, "/home/bob/.aws/credentials"))
                .reason
                == DenyReason::SensitivePathDenied(SensitivePathKind::AwsCredentials)
        );
        assert!(
            must_err(b2.check_fs(CrateId::ROOT, FsAccess::Read, "/root/.gnupg/secring.gpg"))
                .reason
                == DenyReason::SensitivePathDenied(SensitivePathKind::GnupgKeyring)
        );
        assert!(
            must_err(b2.check_fs(CrateId::ROOT, FsAccess::Read, "/home/ci/.kube/config")).reason
                == DenyReason::SensitivePathDenied(SensitivePathKind::KubeConfig)
        );
        assert!(
            must_err(b2.check_fs(CrateId::ROOT, FsAccess::Read, "/etc/shadow")).reason
                == DenyReason::SensitivePathDenied(SensitivePathKind::EtcShadow)
        );
    });
}

#[test]
fn cloud_metadata_ips_and_secret_env_blocking() {
    run_leak_checked(|alloc| {
        let mut policy = LinearGuard::new(
            CapabilityPolicy::remote_run_default(),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        // Grant broad 169.254.0.0/16 and *.google.internal — metadata endpoints MUST still be denied!
        ok(policy.allow_net(
            NetRule::new(
                NetKind::Connect,
                HostPattern::CidrV4(ok(CidrV4::new([169, 254, 0, 0], 16))),
                PortRange::any(),
            ),
            alloc,
        ));
        ok(policy.allow_net(
            NetRule::new(
                NetKind::Connect,
                HostPattern::SuffixDomain(ok(FixedHost::from_suffix_domain("google.internal"))),
                PortRange::any(),
            ),
            alloc,
        ));
        ok(policy.allow_net(
            NetRule::new(
                NetKind::Connect,
                HostPattern::ExactHost(ok(FixedHost::from_host("fd00:ec2::254"))),
                PortRange::any(),
            ),
            alloc,
        ));
        ok(policy.allow_net(
            NetRule::new(NetKind::Connect, HostPattern::LoopbackOnly, PortRange::single(8080)),
            alloc,
        ));

        // Allow safe env and one explicitly allowlisted secret env.
        ok(policy.allow_env(ok(EnvRule::new("TERM")), alloc));
        ok(policy.allow_env(ok(EnvRule::new("EXPLICIT_API_KEY")), alloc));

        let table = match CrateCapabilityTable::new(
            CrateId::ROOT,
            "main",
            ok(policy.try_clone_in(alloc)),
        ) {
            Ok(t) => t,
            Err((p, _)) => {
                p.free(alloc);
                panic!("failed to build table");
            }
        };
        let mut broker = LinearGuard::new(CapabilityBroker::new(table), |b: CapabilityBroker<'_>| {
            b.free(alloc);
        });

        // Metadata endpoints blocked despite broad allow rules!
        assert!(
            must_err(broker.check_net(CrateId::ROOT, NetKind::Connect, "169.254.169.254", 80))
                .reason
                == DenyReason::CloudMetadataIpDenied
        );
        assert!(
            must_err(broker.check_net(CrateId::ROOT, NetKind::Connect, "fd00:ec2::254", 80)).reason
                == DenyReason::CloudMetadataIpDenied
        );
        assert!(
            must_err(broker.check_net(CrateId::ROOT, NetKind::Connect, "[FD00:0EC2:0::0254]", 80))
                .reason
                == DenyReason::CloudMetadataIpDenied
        );
        assert!(
            must_err(broker.check_net(
                CrateId::ROOT,
                NetKind::Connect,
                "metadata.google.internal",
                80,
            ))
            .reason
                == DenyReason::CloudMetadataIpDenied
        );

        // Non-metadata host in 169.254.0.0/16 and loopback:8080 succeed.
        assert!(broker.check_net(CrateId::ROOT, NetKind::Connect, "169.254.1.10", 443).is_ok());
        assert!(broker.check_net(CrateId::ROOT, NetKind::Connect, "127.0.0.1", 8080).is_ok());
        assert!(broker.check_net(CrateId::ROOT, NetKind::Connect, "127.0.0.1", 9090).is_err());

        // Env checks: TERM allowed, EXPLICIT_API_KEY allowed, AWS_SECRET_ACCESS_KEY & GITHUB_TOKEN denied!
        assert!(broker.check_env(CrateId::ROOT, "TERM").is_ok());
        assert!(broker.check_env(CrateId::ROOT, "EXPLICIT_API_KEY").is_ok());
        assert!(
            must_err(broker.check_env(CrateId::ROOT, "AWS_SECRET_ACCESS_KEY")).reason
                == DenyReason::SecretEnvVarDenied
        );
        assert!(
            must_err(broker.check_env(CrateId::ROOT, "GITHUB_TOKEN")).reason
                == DenyReason::SecretEnvVarDenied
        );
        assert!(
            must_err(broker.check_env(CrateId::ROOT, "MY_DB_SECRET")).reason
                == DenyReason::SecretEnvVarDenied
        );
    });
}

#[test]
fn per_crate_isolation_and_attenuated_dep_grants() {
    run_leak_checked(|alloc| {
        let root_policy = ok(CapabilityPolicy::workspace_dev_default("/work/proj", alloc));
        let table = match CrateCapabilityTable::new(CrateId::ROOT, "main", root_policy) {
            Ok(t) => t,
            Err((p, _)) => {
                p.free(alloc);
                panic!("failed to build table");
            }
        };

        let mut broker = LinearGuard::new(CapabilityBroker::new(table), |b: CapabilityBroker<'_>| {
            b.free(alloc);
        });
        let serde_id = CrateId(1);
        let helper_id = CrateId(2);
        let unregistered_id = CrateId(99);

        // Register `serde_json` as default pure dependency (ZERO capabilities).
        ok(broker.table_mut().register_pure_dependency(serde_id, "serde_json", alloc));

        // Try granting `helper_id` wider capabilities (`/` + network + proc) — table MUST
        // attenuate it down to `root_policy` (`/work/proj` only, zero net, zero proc)!
        let mut overbroad = LinearGuard::new(
            CapabilityPolicy::allow_all(),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        ok(overbroad.allow_fs(ok(FsRule::new(FsAccess::ReadWrite, "/")), alloc));
        ok(broker.table_mut().grant_crate_attenuated(helper_id, "helper", &overbroad, alloc));
        let required = CapSet::FS.union(CapSet::ENV);
        ok(broker.check_using_caps(CrateId::ROOT, required));
        ok(broker.check_using_caps(helper_id, CapSet::FS));
        let fs_net = CapSet::FS.union(CapSet::NET);
        assert!(broker.check_using_caps(helper_id, fs_net) == Err(CapSet::NET));
        assert!(broker.check_using_caps(serde_id, required) == Err(required));
        assert!(broker.check_using_caps(unregistered_id, required) == Err(required));

        // `main` allowed inside `/work/proj` and `TERM`.
        let grant = ok(broker.check_fs(CrateId::ROOT, FsAccess::Read, "/work/proj/Cargo.toml"));
        assert!(grant.crate_id() == CrateId::ROOT);
        assert!(grant.audit_seq() == 1);
        assert!(broker.check_env(CrateId::ROOT, "TERM").is_ok());

        // `serde_json` is DENIED everything with `PureDependencyIsolated`!
        let denied = must_err(broker.check_fs(serde_id, FsAccess::Read, "/work/proj/Cargo.toml"));
        assert!(denied.crate_id == serde_id);
        assert!(denied.crate_name.as_str() == "serde_json");
        assert!(denied.reason == DenyReason::PureDependencyIsolated);
        assert!(broker.check_env(serde_id, "TERM").is_err());
        assert!(broker.check_net(serde_id, NetKind::Connect, "example.com", 443).is_err());
        assert!(broker.check_proc(serde_id, "sh").is_err());

        // Unregistered transitive dependency also defaults to `pure_dependency()`.
        let unreg = must_err(broker.check_fs(unregistered_id, FsAccess::Read, "/work/proj/a"));
        assert!(unreg.reason == DenyReason::PureDependencyIsolated);

        // `helper` received attenuated subset of `root_policy`: allowed in `/work/proj`, denied
        // outside `/work/proj` and denied network/proc even though it requested `allow_all`!
        assert!(broker.check_fs(helper_id, FsAccess::Read, "/work/proj/data.json").is_ok());
        assert!(broker.check_fs(helper_id, FsAccess::Read, "/etc/hosts").is_err());
        assert!(broker.check_net(helper_id, NetKind::Connect, "example.com", 443).is_err());
        assert!(broker.check_proc(helper_id, "curl").is_err());
    });
}

#[test]
fn blzcap_manifest_canonical_round_trip_and_validation() {
    run_leak_checked(|alloc| {
        // Build two policies with identical rules inserted in OPPOSITE orders.
        let mut p1 = LinearGuard::new(
            ok(CapabilityPolicy::workspace_dev_default("/app", alloc)),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        ok(p1.allow_fs(ok(FsRule::new(FsAccess::Read, "/var/cache")), alloc));
        ok(p1.allow_fs(ok(FsRule::new(FsAccess::Write, "/tmp/out")), alloc));
        ok(p1.deny_fs(ok(FsRule::new(FsAccess::ReadWrite, "/app/secrets")), alloc));
        ok(p1.allow_net(
            NetRule::new(
                NetKind::Connect,
                HostPattern::SuffixDomain(ok(FixedHost::from_suffix_domain("example.com"))),
                ok(PortRange::new(443, 8443)),
            ),
            alloc,
        ));
        ok(p1.allow_net(
            NetRule::new(NetKind::Listen, HostPattern::LoopbackOnly, PortRange::single(3000)),
            alloc,
        ));
        ok(p1.allow_proc(ok(ProcRule::new("git")), alloc));

        let mut p2 = LinearGuard::new(
            CapabilityPolicy::remote_run_default(),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        p2.limits = ResourceLimits::workspace_dev_default();
        ok(p2.allow_fs(ok(FsRule::new(FsAccess::Write, "/tmp/out")), alloc));
        ok(p2.allow_fs(ok(FsRule::new(FsAccess::Read, "/var/cache")), alloc));
        ok(p2.allow_fs(ok(FsRule::new(FsAccess::ReadWrite, "/app")), alloc));
        ok(p2.deny_fs(ok(FsRule::new(FsAccess::ReadWrite, "/app/secrets")), alloc));
        ok(p2.allow_net(
            NetRule::new(NetKind::Listen, HostPattern::LoopbackOnly, PortRange::single(3000)),
            alloc,
        ));
        ok(p2.allow_net(
            NetRule::new(
                NetKind::Connect,
                HostPattern::SuffixDomain(ok(FixedHost::from_suffix_domain("example.com"))),
                ok(PortRange::new(443, 8443)),
            ),
            alloc,
        ));
        ok(p2.allow_env(ok(EnvRule::new("NO_COLOR")), alloc));
        ok(p2.allow_env(ok(EnvRule::new("TZ")), alloc));
        ok(p2.allow_env(ok(EnvRule::new("LANG")), alloc));
        ok(p2.allow_env(ok(EnvRule::new("TERM")), alloc));
        ok(p2.allow_proc(ok(ProcRule::new("git")), alloc));

        let bytes1 = LinearGuard::new(ok(encode_blzcap(&p1, alloc)), |v| v.free(alloc));
        let bytes2 = LinearGuard::new(ok(encode_blzcap(&p2, alloc)), |v| v.free(alloc));

        // Canonical deterministic encoding: byte-identical regardless of insertion order!
        assert!(bytes1.as_slice().starts_with(&BLZCAP_MAGIC));
        assert!(bytes1.as_slice() == bytes2.as_slice());

        // Verified decode round-trips cleanly.
        let verified = LinearGuard::new(
            ok(decode_blzcap(bytes1.as_slice(), alloc)),
            |m| m.free(alloc),
        );
        let re_encoded =
            LinearGuard::new(ok(encode_blzcap(verified.policy(), alloc)), |v| v.free(alloc));
        assert!(re_encoded.as_slice() == bytes1.as_slice());

        // Reject truncated input.
        assert!(
            must_err_manifest(decode_blzcap(&bytes1.as_slice()[..10], alloc), alloc)
                == ManifestError::Truncated
        );

        // Reject corrupted payload with recomputed magic mismatch.
        let mut bad_magic = LinearGuard::new(ok(encode_blzcap(&p1, alloc)), |v| v.free(alloc));
        bad_magic.as_mut_slice()[0] = b'X';
        assert!(
            must_err_manifest(decode_blzcap(bad_magic.as_slice(), alloc), alloc)
                == ManifestError::DigestMismatch
        );
        // Recompute digest over bad magic -> caught as InvalidMagic.
        let plen = bad_magic.as_slice().len() - blaze_blake3::OUT_LEN;
        let bad_digest = blaze_blake3::hash(&bad_magic.as_slice()[..plen]);
        bad_magic.as_mut_slice()[plen..].copy_from_slice(&bad_digest);
        assert!(
            must_err_manifest(decode_blzcap(bad_magic.as_slice(), alloc), alloc)
                == ManifestError::InvalidMagic
        );
    });
}

#[test]
fn actionable_zero_fmt_denial_formatter() {
    run_leak_checked(|alloc| {
        let root_policy = CapabilityPolicy::remote_run_default();
        let table = match CrateCapabilityTable::new(CrateId::ROOT, "app", root_policy) {
            Ok(t) => t,
            Err((p, _)) => {
                p.free(alloc);
                panic!("failed to build table");
            }
        };
        let dep = CrateId(7);
        let mut broker = LinearGuard::new(CapabilityBroker::new(table), |b: CapabilityBroker<'_>| {
            b.free(alloc);
        });
        ok(broker.table_mut().register_pure_dependency(dep, "serde_json", alloc));

        let denied_fs = must_err(broker.check_fs(dep, FsAccess::Read, "/etc/hosts"));
        let mut buf = FixedString::<512>::new();
        write_cap_denied(&denied_fs, &mut buf);
        let txt = buf.text().unwrap();
        assert!(txt.contains("serde_json"));
        assert!(txt.contains("filesystem read '/etc/hosts'"));
        assert!(txt.contains("--allow-read=/etc/hosts"));
        assert!(txt.contains("[capabilities.serde_json]"));

        let denied_net =
            must_err(broker.check_net(CrateId::ROOT, NetKind::Connect, "api.example.com", 443));
        buf.clear();
        write_cap_denied(&denied_net, &mut buf);
        let net_txt = buf.text().unwrap();
        assert!(net_txt.contains("api.example.com:443"));
        assert!(net_txt.contains("--allow-net=api.example.com:443"));
        assert!(net_txt.contains("[capabilities] net_connect = [\"api.example.com:443\"]"));

        let denied_env = must_err(broker.check_env(CrateId::ROOT, "OPENAI_API_KEY"));
        buf.clear();
        write_cap_denied(&denied_env, &mut buf);
        let env_txt = buf.text().unwrap();
        assert!(env_txt.contains("--allow-env=OPENAI_API_KEY"));
        assert!(env_txt.contains("secret-looking environment variable"));

        let denied_proc = must_err(broker.check_proc(CrateId::ROOT, "curl"));
        buf.clear();
        write_cap_denied(&denied_proc, &mut buf);
        let proc_txt = buf.text().unwrap();
        assert!(proc_txt.contains("--allow-proc=curl"));
        assert!(proc_txt.contains("proc = [\"curl\"]"));
    });
}

#[test]
fn landlock_combines_full_sections_and_builtin_masks() {
    use blaze_text::Writes;
    use crate::policy::MAX_POLICY_RULES_PER_SECTION;

    run_leak_checked(|alloc| {
        let mut policy = LinearGuard::new(
            CapabilityPolicy::remote_run_default(),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        for i in 0..MAX_POLICY_RULES_PER_SECTION {
            let mut path = FixedString::<32>::new();
            let _ = path.str("/data/").int(i);
            ok(policy.allow_fs(ok(FsRule::new(FsAccess::Read, path.as_str())), alloc));
            ok(policy.deny_fs(ok(FsRule::new(FsAccess::Write, path.as_str())), alloc));
        }
        let extra = ok(FsRule::new(FsAccess::Read, "/extra"));
        assert!(policy.allow_fs(extra, alloc) == Err(crate::CapError::RuleLimitExceeded));
        ok(policy.allow_proc(ok(ProcRule::new("/bin/tool")), alloc));
        ok(policy.deny_proc(ok(ProcRule::new("/bin/other")), alloc));

        let plan = LinearGuard::new(ok(synthesize_linux_landlock(&policy, alloc)), |p| p.free(alloc));
        assert!(plan.path_rules().len() == MAX_POLICY_RULES_PER_SECTION + 1);
        assert!(plan.strict_deny_paths().len() == MAX_POLICY_RULES_PER_SECTION + 2);
        assert!(plan.path_rules().iter().any(|r| r.path.as_str() == "/bin/tool"));
        assert!(plan.strict_deny_paths().iter().any(|p| p.as_str() == "/etc/shadow"));
        assert!(plan.strict_deny_paths().iter().any(|p| p.as_str() == "/bin/other"));
    });
}

#[test]
fn seatbelt_sbpl_and_linux_landlock_synthesis() {
    run_leak_checked(|alloc| {
        let mut policy = LinearGuard::new(
            ok(CapabilityPolicy::workspace_dev_default("/work/app", alloc)),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        ok(policy.deny_fs(ok(FsRule::new(FsAccess::ReadWrite, "/work/app/private")), alloc));
        ok(policy.allow_net(
            NetRule::new(
                NetKind::Connect,
                HostPattern::ExactHost(ok(FixedHost::from_host("api.example.com"))),
                PortRange::single(443),
            ),
            alloc,
        ));

        let mut sbpl = FixedString::<2048>::new();
        synthesize_macos_seatbelt(&policy, &mut sbpl);
        let sbpl_text = sbpl.text().unwrap();
        assert!(sbpl_text.starts_with("(version 1)\n(deny default)\n"));
        assert!(sbpl_text.contains("(allow file-read* file-write* (subpath \"/work/app\"))"));
        assert!(sbpl_text.contains("(allow network-outbound (remote tcp \"api.example.com:443\"))"));
        assert!(sbpl_text.contains("(deny file-read* file-write* (subpath \"/etc/shadow\"))"));
        assert!(sbpl_text.contains("(deny network-outbound (remote ip \"169.254.169.254:*\"))"));
        assert!(sbpl_text.contains("(deny file-read* file-write* (subpath \"/work/app/private\"))"));
        // Verify Seatbelt last-match-wins ordering: allow appears BEFORE deny!
        let allow_pos =
            sbpl_text.find("(allow file-read* file-write* (subpath \"/work/app\"))").unwrap();
        let deny_pos = sbpl_text
            .find("(deny file-read* file-write* (subpath \"/work/app/private\"))")
            .unwrap();
        assert!(allow_pos < deny_pos);

        // Different destinations share one Landlock port rule.
        ok(policy.allow_net(
            NetRule::new(NetKind::Connect, HostPattern::LoopbackOnly, PortRange::single(443)),
            alloc,
        ));
        let plan =
            LinearGuard::new(ok(synthesize_linux_landlock(&policy, alloc)), |p| p.free(alloc));
        assert!(plan.abi_version == LANDLOCK_ABI_VERSION);
        assert!(plan.handled_access_fs != 0);
        assert!(plan.handled_access_net != 0);
        assert!(plan.path_rules().len() == 1);
        assert!(plan.path_rules()[0].path.as_str() == "/work/app");
        assert!((plan.path_rules()[0].access_rights & LANDLOCK_ACCESS_FS_READ_FILE) != 0);
        assert!((plan.path_rules()[0].access_rights & LANDLOCK_ACCESS_FS_WRITE_FILE) != 0);
        assert!(plan.net_port_rules().len() == 1);
        assert!(plan.net_port_rules()[0].port == 443);
        assert!(plan.net_port_rules()[0].access_rights == LANDLOCK_ACCESS_NET_CONNECT_TCP);
        assert!(plan.requires_mount_ns_masking);
        assert!(plan.requires_seccomp_metadata_filter);
        assert!(plan.strict_deny_paths().len() == 2);

        let mut plan_text = FixedString::<1024>::new();
        write_landlock_plan(&plan, &mut plan_text);
        let rendered = plan_text.text().unwrap();
        assert!(rendered.contains("landlock abi=v4"));
        assert!(rendered.contains("allow path=/work/app"));
        assert!(rendered.contains("allow tcp_port=443"));
        assert!(rendered.contains("mask_deny path=/work/app/private"));
    });
}

// =================================================================================================
// 256-Seed Monotone Attenuation DST & Planted-Bug Controls (Rule 43 & Rule 53)
// =================================================================================================

const SAMPLE_PATHS: [&str; 12] = [
    "/",
    "/app",
    "/app/data",
    "/app/data/file.txt",
    "/app/data/sub/x",
    "/app/data-secret",
    "/app/data2",
    "/app/.env",
    "/Users/u/.ssh/id_rsa",
    "/etc/shadow",
    "/tmp",
    "/tmp/out",
];

const SAMPLE_HOSTS: [&str; 11] = [
    "localhost",
    "127.0.0.1",
    "127.0.1.5",
    "::1",
    "example.com",
    "api.example.com",
    "v2.api.example.com",
    "evil-example.com",
    "10.0.1.5",
    "169.254.169.254",
    "metadata.google.internal",
];

const SAMPLE_SUFFIXES: [&str; 4] = [
    "example.com",
    "api.example.com",
    "localhost",
    "google.internal",
];

const SAMPLE_PORTS: [u16; 5] = [80, 443, 3000, 8080, 8443];

const SAMPLE_ENVS: [&str; 7] = [
    "TERM",
    "LANG",
    "TZ",
    "NO_COLOR",
    "AWS_SECRET_ACCESS_KEY",
    "GITHUB_TOKEN",
    "APP_MODE",
];

const SAMPLE_PROCS: [&str; 4] = ["git", "sh", "/usr/bin/env", "curl"];

fn draw_fs_access(tape: &Tape, label: &'static str) -> FsAccess {
    match tape.below(3, label) {
        0 => FsAccess::Read,
        1 => FsAccess::Write,
        _ => FsAccess::ReadWrite,
    }
}

fn draw_net_kind(tape: &Tape, label: &'static str) -> NetKind {
    if tape.coin(label) { NetKind::Listen } else { NetKind::Connect }
}

fn draw_host_pattern(tape: &Tape) -> HostPattern {
    match tape.below(4, "host_pat_kind") {
        0 => {
            let h = *tape.pick(&SAMPLE_HOSTS, "exact_host").unwrap();
            HostPattern::ExactHost(ok(FixedHost::from_host(h)))
        }
        1 => {
            let s = *tape.pick(&SAMPLE_SUFFIXES, "suffix_domain").unwrap();
            HostPattern::SuffixDomain(ok(FixedHost::from_suffix_domain(s)))
        }
        2 => HostPattern::LoopbackOnly,
        _ => {
            let cidr = match tape.below(4, "cidr_choice") {
                0 => ok(CidrV4::new([127, 0, 0, 0], 8)),
                1 => ok(CidrV4::new([127, 0, 1, 0], 24)),
                2 => ok(CidrV4::new([10, 0, 0, 0], 8)),
                _ => ok(CidrV4::new([169, 254, 0, 0], 16)),
            };
            HostPattern::CidrV4(cidr)
        }
    }
}

fn draw_port_range(tape: &Tape) -> PortRange {
    let a = *tape.pick(&SAMPLE_PORTS, "port_a").unwrap();
    let b = *tape.pick(&SAMPLE_PORTS, "port_b").unwrap();
    if a <= b {
        ok(PortRange::new(a, b))
    } else {
        ok(PortRange::new(b, a))
    }
}

fn draw_policy<'id, A: core::alloc::Allocator>(
    tape: &Tape,
    alloc: &BrandedAlloc<'id, A>,
) -> CapabilityPolicy<'id> {
    let mut p = LinearGuard::new(CapabilityPolicy::pure_dependency(), |p: CapabilityPolicy<'id>| {
        p.free(alloc);
    });
    p.allow_all = tape.coin("allow_all");
    p.enforce_builtin_denies = !tape.coin("disable_builtin_denies");
    p.allow_stdio = tape.coin("allow_stdio");
    p.allow_monotonic_clock = tape.coin("allow_clock");
    p.allow_deterministic_rng = tape.coin("allow_rng");
    p.limits = ResourceLimits {
        max_memory_bytes: (tape.below(8, "mem_tier") + 1) * 1024 * 1024,
        max_fuel: (tape.below(8, "fuel_tier") + 1) * 1000,
        max_open_fds: u32::try_from(tape.below(64, "fd_cap")).unwrap(),
    };

    let n_fs_allow = tape.below(4, "n_fs_allow");
    for _ in 0..n_fs_allow {
        let path = *tape.pick(&SAMPLE_PATHS, "fs_allow_path").unwrap();
        let access = draw_fs_access(tape, "fs_allow_access");
        ok(p.allow_fs(ok(FsRule::new(access, path)), alloc));
    }
    let n_fs_deny = tape.below(3, "n_fs_deny");
    for _ in 0..n_fs_deny {
        let path = *tape.pick(&SAMPLE_PATHS, "fs_deny_path").unwrap();
        let access = draw_fs_access(tape, "fs_deny_access");
        ok(p.deny_fs(ok(FsRule::new(access, path)), alloc));
    }

    let n_net_allow = tape.below(4, "n_net_allow");
    for _ in 0..n_net_allow {
        let kind = draw_net_kind(tape, "net_allow_kind");
        let host = draw_host_pattern(tape);
        let port = draw_port_range(tape);
        ok(p.allow_net(NetRule::new(kind, host, port), alloc));
    }
    let n_net_deny = tape.below(3, "n_net_deny");
    for _ in 0..n_net_deny {
        let kind = draw_net_kind(tape, "net_deny_kind");
        let host = draw_host_pattern(tape);
        let port = draw_port_range(tape);
        ok(p.deny_net(NetRule::new(kind, host, port), alloc));
    }

    let n_env_allow = tape.below(4, "n_env_allow");
    for _ in 0..n_env_allow {
        let var = *tape.pick(&SAMPLE_ENVS, "env_allow_var").unwrap();
        ok(p.allow_env(ok(EnvRule::new(var)), alloc));
    }
    let n_env_deny = tape.below(3, "n_env_deny");
    for _ in 0..n_env_deny {
        let var = *tape.pick(&SAMPLE_ENVS, "env_deny_var").unwrap();
        ok(p.deny_env(ok(EnvRule::new(var)), alloc));
    }

    let n_proc_allow = tape.below(3, "n_proc_allow");
    for _ in 0..n_proc_allow {
        let exe = *tape.pick(&SAMPLE_PROCS, "proc_allow_exe").unwrap();
        ok(p.allow_proc(ok(ProcRule::new(exe)), alloc));
    }
    let n_proc_deny = tape.below(2, "n_proc_deny");
    for _ in 0..n_proc_deny {
        let exe = *tape.pick(&SAMPLE_PROCS, "proc_deny_exe").unwrap();
        ok(p.deny_proc(ok(ProcRule::new(exe)), alloc));
    }

    LinearGuard::dismiss(p)
}

fn check_monotone_attenuation_case(tape: &Tape, plant: CapPlant) -> Result<(), Broke> {
    run_leak_checked(|alloc| {
        let parent = LinearGuard::new(draw_policy(tape, alloc), |p: CapabilityPolicy<'_>| {
            p.free(alloc);
        });
        let child = LinearGuard::new(draw_policy(tape, alloc), |p: CapabilityPolicy<'_>| {
            p.free(alloc);
        });
        let att = LinearGuard::new(
            ok(parent.attenuate_planted(&child, alloc, plant)),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        let att_comm = LinearGuard::new(
            ok(child.attenuate_planted(&parent, alloc, plant)),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );

        // Verify ResourceLimits monotonicity.
        if att.limits.max_memory_bytes > parent.limits.max_memory_bytes
            || att.limits.max_memory_bytes > child.limits.max_memory_bytes
            || att.limits.max_fuel > parent.limits.max_fuel
            || att.limits.max_fuel > child.limits.max_fuel
            || att.limits.max_open_fds > parent.limits.max_open_fds
            || att.limits.max_open_fds > child.limits.max_open_fds
        {
            return Err(broke!(oracle: "attenuated resource limits widened beyond parent or child"));
        }

        // Verify .blzcap round-trip preserves exact decisions.
        let encoded = LinearGuard::new(ok(encode_blzcap(&att, alloc)), |v| v.free(alloc));
        let decoded = LinearGuard::new(
            ok(decode_blzcap(encoded.as_slice(), alloc)),
            |m| m.free(alloc),
        );

        // Exhaustively probe all sample FS paths and access modes.
        for &path in &SAMPLE_PATHS {
            for access in [FsAccess::Read, FsAccess::Write, FsAccess::ReadWrite] {
                let p_ok = parent.evaluate_fs(access, path, CapPlant::None).is_ok();
                let c_ok = child.evaluate_fs(access, path, CapPlant::None).is_ok();
                let a_ok = att.evaluate_fs(access, path, plant).is_ok();
                let comm_ok = att_comm.evaluate_fs(access, path, plant).is_ok();
                let rt_ok = decoded.policy().evaluate_fs(access, path, CapPlant::None).is_ok();

                if a_ok && (!p_ok || !c_ok) {
                    return Err(broke!(oracle: "FS monotonicity violated on ", path));
                }
                if plant == CapPlant::None && a_ok != (p_ok && c_ok) {
                    return Err(broke!(oracle: "FS exact intersection violated on ", path));
                }
                if plant == CapPlant::None && (a_ok != comm_ok || a_ok != rt_ok) {
                    return Err(broke!(oracle: "FS commutativity/roundtrip mismatch on ", path));
                }
            }
        }

        // Exhaustively probe all sample Net hosts, kinds, and ports.
        for &host in &SAMPLE_HOSTS {
            for kind in [NetKind::Connect, NetKind::Listen] {
                for &port in &SAMPLE_PORTS {
                    let p_ok = parent.evaluate_net(kind, host, port, CapPlant::None).is_ok();
                    let c_ok = child.evaluate_net(kind, host, port, CapPlant::None).is_ok();
                    let a_ok = att.evaluate_net(kind, host, port, plant).is_ok();
                    let comm_ok = att_comm.evaluate_net(kind, host, port, plant).is_ok();
                    let rt_ok = decoded
                        .policy()
                        .evaluate_net(kind, host, port, CapPlant::None)
                        .is_ok();

                    if a_ok && (!p_ok || !c_ok) {
                        return Err(broke!(oracle: "Net monotonicity violated on ", host, ":", port));
                    }
                    if plant == CapPlant::None && a_ok != (p_ok && c_ok) {
                        return Err(broke!(
                            oracle: "Net exact intersection violated on ",
                            host,
                            ":",
                            port
                        ));
                    }
                    if plant == CapPlant::None && (a_ok != comm_ok || a_ok != rt_ok) {
                        return Err(broke!(
                            oracle: "Net commutativity/roundtrip mismatch on ",
                            host,
                            ":",
                            port
                        ));
                    }
                }
            }
        }

        // Exhaustively probe all sample Env variables.
        for &var in &SAMPLE_ENVS {
            let p_ok = parent.evaluate_env(var).is_ok();
            let c_ok = child.evaluate_env(var).is_ok();
            let a_ok = att.evaluate_env(var).is_ok();
            let comm_ok = att_comm.evaluate_env(var).is_ok();
            let rt_ok = decoded.policy().evaluate_env(var).is_ok();

            if a_ok && (!p_ok || !c_ok) {
                return Err(broke!(oracle: "Env monotonicity violated on ", var));
            }
            if plant == CapPlant::None && a_ok != (p_ok && c_ok) {
                return Err(broke!(oracle: "Env exact intersection violated on ", var));
            }
            if plant == CapPlant::None && (a_ok != comm_ok || a_ok != rt_ok) {
                return Err(broke!(oracle: "Env commutativity/roundtrip mismatch on ", var));
            }
        }

        // Exhaustively probe all sample Proc executables.
        for &exe in &SAMPLE_PROCS {
            let p_ok = parent.evaluate_proc(exe).is_ok();
            let c_ok = child.evaluate_proc(exe).is_ok();
            let a_ok = att.evaluate_proc(exe).is_ok();
            let comm_ok = att_comm.evaluate_proc(exe).is_ok();
            let rt_ok = decoded.policy().evaluate_proc(exe).is_ok();

            if a_ok && (!p_ok || !c_ok) {
                return Err(broke!(oracle: "Proc monotonicity violated on ", exe));
            }
            if plant == CapPlant::None && a_ok != (p_ok && c_ok) {
                return Err(broke!(oracle: "Proc exact intersection violated on ", exe));
            }
            if plant == CapPlant::None && (a_ok != comm_ok || a_ok != rt_ok) {
                return Err(broke!(oracle: "Proc commutativity/roundtrip mismatch on ", exe));
            }
        }

        Ok(())
    })
}

/// The invariant: for EVERY random `(parent, child, probe)` across 256 seeds,
/// `parent.attenuate(&child)` NEVER grants any FS, Net, Env, or Proc request denied by `parent`
/// or `child`, equals their exact set-theoretic intersection, monotonically bounds
/// `ResourceLimits`, commutes on all probes, and survives `.blzcap` encode/decode round-trip.
#[test]
fn monotone_attenuation_holds_across_256_seeds() {
    check(Config::cases(256), |tape| check_monotone_attenuation_case(tape, CapPlant::None));
}

#[test]
fn the_oracle_catches_attenuate_union_instead_of_intersection() {
    let verdict = search(Config::cases(256), |tape| {
        check_monotone_attenuation_case(tape, CapPlant::AttenuateUnionInsteadOfIntersection)
    });
    assert!(
        matches!(verdict, Verdict::Failed(_)),
        "oracle MUST catch CapPlant::AttenuateUnionInsteadOfIntersection"
    );
}

#[test]
fn the_oracle_catches_fs_prefix_without_segment_boundary() {
    // Direct check + DST oracle control for `/app/data` erroneously matching `/app/data2` & `/app/data-secret`.
    assert!(!path_matches_prefix("/app/data2", "/app/data"));
    assert!(!path_matches_prefix("/app/data-secret", "/app/data"));
    assert!(path_matches_prefix_planted(
        "/app/data2",
        "/app/data",
        CapPlant::FsPrefixWithoutSegmentBoundary
    ));

    let verdict = search(Config::cases(256), |tape| {
        check_monotone_attenuation_case(tape, CapPlant::FsPrefixWithoutSegmentBoundary)
    });
    assert!(
        matches!(verdict, Verdict::Failed(_)),
        "oracle MUST catch CapPlant::FsPrefixWithoutSegmentBoundary"
    );
}

#[test]
fn the_oracle_catches_skipped_metadata_ip_deny() {
    let verdict = search(Config::cases(256), |tape| {
        check_monotone_attenuation_case(tape, CapPlant::SkipMetadataIpDeny)
    });
    assert!(
        matches!(verdict, Verdict::Failed(_)),
        "oracle MUST catch CapPlant::SkipMetadataIpDeny"
    );
}

#[test]
fn the_oracle_catches_corrupted_blzcap_blake3_trailer() {
    run_leak_checked(|alloc| {
        let policy = LinearGuard::new(
            ok(CapabilityPolicy::workspace_dev_default("/app/data", alloc)),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        let mut bytes = LinearGuard::new(ok(encode_blzcap(&policy, alloc)), |v| v.free(alloc));

        // Flip a bit in the 32-byte BLAKE3 trailer.
        let last = bytes.as_slice().len() - 1;
        bytes.as_mut_slice()[last] ^= 0x01;

        // Real decoder MUST reject corrupted BLAKE3 trailer.
        assert!(
            must_err_manifest(decode_blzcap(bytes.as_slice(), alloc), alloc)
                == ManifestError::DigestMismatch
        );

        // Planted bug `SkipManifestTrailerVerify` falsely accepts the corrupted trailer -> proves
        // the BLAKE3 verification oracle is load-bearing!
        let falsely_accepted = LinearGuard::new(
            ok(decode_blzcap_planted(
                bytes.as_slice(),
                alloc,
                CapPlant::SkipManifestTrailerVerify,
            )),
            |m| m.free(alloc),
        );
        assert!(falsely_accepted.policy().fs_allow.len() == 1);
    });
}

#[test]
fn invalid_path_prefix_cannot_turn_into_a_root_grant() {
    run_leak_checked(|alloc| {
        assert!(path_matches_prefix("/child", "/"));
        assert!(!path_matches_prefix("/child", ""));
        assert!(!path_matches_prefix("/child/../private", "/child"));
        let mut policy = LinearGuard::new(
            CapabilityPolicy::remote_run_default(),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        let rule = FsRule {
            access: FsAccess::Read,
            canonical_prefix: crate::FixedPath::for_denial_display(""),
        };
        assert!(policy.allow_fs(rule, alloc).is_err());
        ok(policy.fs_allow.try_extend_from_slice(alloc, &[rule]));
        assert!(policy.evaluate_fs(FsAccess::Read, "/child", CapPlant::None).is_err());
    });
}

#[test]
fn network_denies_cover_equivalent_ip_spellings() {
    run_leak_checked(|alloc| {
        let mut policy = LinearGuard::new(
            CapabilityPolicy::allow_all(),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        policy.enforce_builtin_denies = true;
        for host in ["::ffff:169.254.169.254", "[::ffff:169.254.170.2]", "::ffff:a9fe:aa02"] {
            assert!(must_err(policy.evaluate_net(NetKind::Connect, host, 80, CapPlant::None))
                == crate::policy::NetDenyCause::CloudMetadataIp);
        }
        for host in ["[localhost]", "example.com:80", "127.1", "0xa9fea9fe", "010.1.1.1"] {
            assert!(FixedHost::from_host(host).is_err());
        }
        let malformed = CidrV4 { addr: [10, 1, 2, 3], prefix_len: 33 };
        assert!(!malformed.contains(malformed.addr));
        let rule = NetRule::new(NetKind::Connect, HostPattern::CidrV4(malformed), PortRange::any());
        assert!(policy.allow_net(rule, alloc).is_err());
        assert!(policy.deny_net(rule, alloc).is_err());
        let subnet = ok(CidrV4::new([10, 0, 0, 0], 8));
        assert!(subnet.intersect(malformed).is_none());
        ok(policy.deny_net(
            NetRule::new(NetKind::Connect, HostPattern::CidrV4(subnet), PortRange::single(80)),
            alloc,
        ));
        assert!(policy.evaluate_net(NetKind::Connect, "::ffff:10.1.2.3", 80, CapPlant::None).is_err());
        assert!(policy.evaluate_net(NetKind::Connect, "::ffff:10.1.2.3", 81, CapPlant::None).is_ok());
        assert!(policy.evaluate_env("APP_Credentials_File").is_err());
        ok(policy.allow_env(ok(EnvRule::new("APP_Credentials_File")), alloc));
        assert!(policy.evaluate_env("APP_Credentials_File").is_ok());
    });
}

#[test]
fn root_is_a_filesystem_prefix_but_never_an_executable() {
    run_leak_checked(|alloc| {
        assert!(FsRule::new(FsAccess::Read, "/").is_ok());
        assert!(ProcRule::new("/").is_err());
        let mut policy = LinearGuard::new(
            CapabilityPolicy::allow_all(),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        let rule = ProcRule { executable: ok(crate::FixedName::from_name("/")) };
        assert!(policy.allow_proc(rule, alloc).is_err());
        assert!(policy.evaluate_proc("/").is_err());
        assert!(policy.evaluate_proc("/bin/tool").is_ok());
        assert!(policy.evaluate_fs(FsAccess::Read, "/", CapPlant::None).is_ok());
    });
}
