//! Tier-2 native C FFI OS confinement synthesizers (`synthesize_macos_seatbelt` and
//! `synthesize_linux_landlock`).
//!
//! Pure safe Rust runs directly inside Lean-4 SFI + [`crate::CapabilityBroker`] with zero OS
//! sandbox overhead. These pure sans-IO compilers synthesize minimal macOS Seatbelt SBPL profiles
//! and Linux Landlock ABI v4 path/port plans strictly for Tier-2 binaries that link unverified
//! native C FFI.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{
    Alloc, Brand, BrandedAlloc, DropWith, Erased, LinearGuard,
    cap::{BTreeSet, CompactVec},
};
use blaze_text::{Put, Writes};

use crate::policy::{
    CapError, CapabilityPolicy, FixedPath, FsAccess, HostPattern, MAX_POLICY_RULES_PER_SECTION, NetKind,
};

/// Linux Landlock ABI version targeted (v4 adds TCP bind/connect network rules).
pub const LANDLOCK_ABI_VERSION: u32 = 4;

/// Linux Landlock filesystem access bit constants (`<linux/landlock.h>`).
pub const LANDLOCK_ACCESS_FS_EXECUTE: u64 = 1 << 0;
pub const LANDLOCK_ACCESS_FS_WRITE_FILE: u64 = 1 << 1;
pub const LANDLOCK_ACCESS_FS_READ_FILE: u64 = 1 << 2;
pub const LANDLOCK_ACCESS_FS_READ_DIR: u64 = 1 << 3;
pub const LANDLOCK_ACCESS_FS_REMOVE_DIR: u64 = 1 << 4;
pub const LANDLOCK_ACCESS_FS_REMOVE_FILE: u64 = 1 << 5;
pub const LANDLOCK_ACCESS_FS_MAKE_REG: u64 = 1 << 9;
pub const LANDLOCK_ACCESS_FS_TRUNCATE: u64 = 1 << 14;

/// Linux Landlock network access bit constants (ABI v4, `<linux/landlock.h>`).
pub const LANDLOCK_ACCESS_NET_BIND_TCP: u64 = 1 << 0;
pub const LANDLOCK_ACCESS_NET_CONNECT_TCP: u64 = 1 << 1;

const LANDLOCK_READ_MASK: u64 = LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR;
const LANDLOCK_WRITE_MASK: u64 = LANDLOCK_ACCESS_FS_WRITE_FILE
    | LANDLOCK_ACCESS_FS_REMOVE_DIR
    | LANDLOCK_ACCESS_FS_REMOVE_FILE
    | LANDLOCK_ACCESS_FS_MAKE_REG
    | LANDLOCK_ACCESS_FS_TRUNCATE;
// ABI v4 defines every right from EXECUTE through TRUNCATE. Unhandled
// rights (including directory, symlink and device creation) remain allowed.
const LANDLOCK_HANDLED_FS_ALL: u64 = (LANDLOCK_ACCESS_FS_TRUNCATE << 1) - 1;
const LANDLOCK_HANDLED_NET_ALL: u64 =
    LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP;

/// Synthesizes a deterministic minimal macOS Seatbelt SBPL profile for Tier-2 C FFI confinement
/// directly into `out` (zero `core::fmt`, zero heap allocation).
///
/// Rule ordering obeys Seatbelt's last-match-wins precedence:
/// 1. `(version 1)` and `(deny default)`
/// 2. Explicit `(allow ...)` rules from `policy`
/// 3. Built-in sensitive path / cloud metadata denials (when `enforce_builtin_denies`)
/// 4. Explicit `(deny ...)` rules from `policy` (so explicit denies ALWAYS override allows)
pub fn synthesize_macos_seatbelt<P: Put + ?Sized>(policy: &CapabilityPolicy<'_>, out: &mut P) {
    let _ = out.str("(version 1)\n(deny default)\n");
    if crate::manifest::validate_export_rules(policy).is_err() {
        let _ = out.str("; invalid capability rule, denying all access\n");
        return;
    }

    if policy.allow_all {
        let _ = out.str("(allow default)\n");
    } else {
        // Basic process/Mach/sysctl read-only stubs needed by native C runtime startup.
        if policy.allow_stdio {
            let _ = out.str("(allow file-read* file-write* (literal \"/dev/null\"))\n");
        }

        // Filesystem allow rules.
        for rule in policy.fs_allow.as_slice() {
            let ops = seatbelt_fs_ops(rule.access);
            let _ = out.str("(allow ").str(ops).str(" (subpath \"");
            write_sbpl_escaped(rule.canonical_prefix.as_str(), out);
            let _ = out.str("\"))\n");
        }

        // Network allow rules.
        for rule in policy.net_allow.as_slice() {
            let dir = match rule.kind {
                NetKind::Connect => "network-outbound",
                NetKind::Listen => "network-inbound",
            };
            let scope = match rule.kind {
                NetKind::Connect => "remote",
                NetKind::Listen => "local",
            };
            match &rule.host {
                HostPattern::LoopbackOnly => {
                    let _ = out
                        .str("(allow ")
                        .str(dir)
                        .str(" (")
                        .str(scope)
                        .str(" ip \"localhost:");
                    write_sbpl_port(rule.port.start, rule.port.end, out);
                    let _ = out.str("\"))\n");
                }
                HostPattern::ExactHost(h) => {
                    let _ = out
                        .str("(allow ")
                        .str(dir)
                        .str(" (")
                        .str(scope)
                        .str(" tcp \"");
                    write_sbpl_host(h.as_str(), out);
                    let _ = out.byte(b':');
                    write_sbpl_port(rule.port.start, rule.port.end, out);
                    let _ = out.str("\"))\n");
                }
                HostPattern::SuffixDomain(s) => {
                    for prefix in ["", "*."] {
                        let _ = out.str("(allow ").str(dir).str(" (").str(scope)
                            .str(" tcp \"").str(prefix).str(s.as_str()).byte(b':');
                        write_sbpl_port(rule.port.start, rule.port.end, out);
                        let _ = out.str("\"))\n");
                    }
                }
                HostPattern::CidrV4(c) => {
                    let _ = out
                        .str("(allow ")
                        .str(dir)
                        .str(" (")
                        .str(scope)
                        .str(" ip \"")
                        .show(c)
                        .byte(b':');
                    write_sbpl_port(rule.port.start, rule.port.end, out);
                    let _ = out.str("\"))\n");
                }
            }
        }

        // Subprocess allow rules.
        for rule in policy.proc_allow.as_slice() {
            let _ = out.str("(allow process-exec (literal \"");
            write_sbpl_escaped(rule.executable.as_str(), out);
            let _ = out.str("\"))\n");
        }
    }

    // Built-in sensitive path and cloud metadata denials emitted AFTER allows (last-match wins).
    if policy.enforce_builtin_denies {
        let _ = out.str("(deny file-read* file-write* (subpath \"/etc/shadow\"))\n");
        let _ = out.str("(deny file-read* file-write* (regex #\"/\\.ssh(/|$)\"))\n");
        let _ = out.str("(deny file-read* file-write* (regex #\"/\\.aws(/|$)\"))\n");
        let _ = out.str("(deny file-read* file-write* (regex #\"/\\.gnupg(/|$)\"))\n");
        let _ = out.str("(deny file-read* file-write* (regex #\"/\\.kube(/|$)\"))\n");
        let _ = out.str("(deny file-read* file-write* (regex #\"/\\.env(\\.[^/]*)?(/|$)\"))\n");
        let _ = out.str("(deny network-outbound (remote ip \"169.254.169.254:*\"))\n");
        let _ = out.str("(deny network-outbound (remote ip \"169.254.170.2:*\"))\n");
        let _ = out.str("(deny network-outbound (remote ip \"[fd00:ec2::254]:*\"))\n");
    }

    // Explicit filesystem deny rules (last-match wins).
    for rule in policy.fs_deny.as_slice() {
        let ops = seatbelt_fs_ops(rule.access);
        let _ = out.str("(deny ").str(ops).str(" (subpath \"");
        write_sbpl_escaped(rule.canonical_prefix.as_str(), out);
        let _ = out.str("\"))\n");
    }

    // Explicit network deny rules (last-match wins).
    for rule in policy.net_deny.as_slice() {
        let dir = match rule.kind {
            NetKind::Connect => "network-outbound",
            NetKind::Listen => "network-inbound",
        };
        let scope = match rule.kind {
            NetKind::Connect => "remote",
            NetKind::Listen => "local",
        };
        match &rule.host {
            HostPattern::LoopbackOnly => {
                let _ = out.str("(deny ").str(dir).str(" (").str(scope).str(" ip \"localhost:");
                write_sbpl_port(rule.port.start, rule.port.end, out);
                let _ = out.str("\"))\n");
            }
            HostPattern::ExactHost(h) => {
                let _ = out.str("(deny ").str(dir).str(" (").str(scope).str(" tcp \"");
                write_sbpl_host(h.as_str(), out);
                let _ = out.byte(b':');
                write_sbpl_port(rule.port.start, rule.port.end, out);
                let _ = out.str("\"))\n");
            }
            HostPattern::SuffixDomain(s) => {
                for prefix in ["", "*."] {
                    let _ = out.str("(deny ").str(dir).str(" (").str(scope)
                        .str(" tcp \"").str(prefix).str(s.as_str()).byte(b':');
                    write_sbpl_port(rule.port.start, rule.port.end, out);
                    let _ = out.str("\"))\n");
                }
            }
            HostPattern::CidrV4(c) => {
                let _ = out
                    .str("(deny ")
                    .str(dir)
                    .str(" (")
                    .str(scope)
                    .str(" ip \"")
                    .show(c)
                    .byte(b':');
                write_sbpl_port(rule.port.start, rule.port.end, out);
                let _ = out.str("\"))\n");
            }
        }
    }

    // Explicit subprocess deny rules (last-match wins).
    for rule in policy.proc_deny.as_slice() {
        let _ = out.str("(deny process-exec (literal \"");
        write_sbpl_escaped(rule.executable.as_str(), out);
        let _ = out.str("\"))\n");
    }
}

#[inline]
const fn seatbelt_fs_ops(access: FsAccess) -> &'static str {
    match access {
        FsAccess::Read => "file-read*",
        FsAccess::Write => "file-write*",
        FsAccess::ReadWrite => "file-read* file-write*",
    }
}

fn write_sbpl_host<P: Put + ?Sized>(host: &str, out: &mut P) {
    if host.contains(':') {
        let _ = out.byte(b'[').str(host).byte(b']');
    } else {
        let _ = out.str(host);
    }
}

fn write_sbpl_port<P: Put + ?Sized>(start: u16, end: u16, out: &mut P) {
    if start == 0 && end == u16::MAX {
        let _ = out.byte(b'*');
    } else if start == end {
        let _ = out.int(start);
    } else {
        let _ = out.int(start).byte(b'-').int(end);
    }
}

fn write_sbpl_escaped<P: Put + ?Sized>(text: &str, out: &mut P) {
    for ch in text.chars() {
        match ch {
            '\\' => {
                let _ = out.str("\\\\");
            }
            '"' => {
                let _ = out.str("\\\"");
            }
            '\n' | '\r' | '\0' => {}
            other => {
                let _ = out.char(other);
            }
        }
    }
}

/// One Linux Landlock `LANDLOCK_RULE_PATH_BENEATH` rule.
#[blaze::no_auto]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct LandlockPathRule {
    pub path: FixedPath,
    pub access_rights: u64,
}

/// One Linux Landlock `LANDLOCK_RULE_NET_PORT` rule (ABI v4).
#[blaze::no_auto]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct LandlockNetPortRule {
    pub port: u16,
    pub access_rights: u64,
}

/// Pure sans-IO Linux Landlock ABI v4 confinement plan synthesized from a [`CapabilityPolicy`].
///
/// Because Linux Landlock is strictly additive (allowlist-only), any subtractive `fs_deny` or
/// `enforce_builtin_denies` rule is explicitly recorded in `strict_deny_paths` and
/// `requires_mount_ns_masking` so the Tier-2 Linux driver can apply mount-namespace / seccomp
/// masking rather than silently dropping deny rules (Rule 3: `no-fallback`).
#[blaze::linear]
pub struct LandlockPlan<'id> {
    pub abi_version: u32,
    pub handled_access_fs: u64,
    pub handled_access_net: u64,
    // Keep the vectors behind the brand so callers cannot exchange storage across allocators.
    _brand: Brand<'id>,
    path_rules: CompactVec<LandlockPathRule>,
    net_port_rules: CompactVec<LandlockNetPortRule>,
    strict_deny_paths: CompactVec<FixedPath>,
    pub requires_mount_ns_masking: bool,
    /// The driver must enforce host restrictions, denies and the full port
    /// policy for any direction delegated because it contains a range.
    pub requires_seccomp_metadata_filter: bool,
}

impl<'id> LandlockPlan<'id> {
    /// Allowed filesystem paths in policy order, including executable paths.
    pub fn path_rules(&self) -> &[LandlockPathRule] {
        self.path_rules.as_slice()
    }

    /// Allowed single-port network rules in policy order.
    pub fn net_port_rules(&self) -> &[LandlockNetPortRule] {
        self.net_port_rules.as_slice()
    }

    /// Paths requiring masking in addition to Landlock.
    pub fn strict_deny_paths(&self) -> &[FixedPath] {
        self.strict_deny_paths.as_slice()
    }

    /// Frees all rule vectors in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        self.path_rules.drop_with(erased.handle());
        self.net_port_rules.drop_with(erased.handle());
        self.strict_deny_paths.drop_with(erased.handle());
    }
}

impl<'id, 'a, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for LandlockPlan<'id> {
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Compiles `policy` into a deterministic Linux Landlock ABI v4 [`LandlockPlan`].
pub fn synthesize_linux_landlock<'id, A: Allocator>(
    policy: &CapabilityPolicy<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<LandlockPlan<'id>, CapError> {
    crate::manifest::validate_export_rules(policy)?;
    let plan = LandlockPlan {
        abi_version: LANDLOCK_ABI_VERSION,
        handled_access_fs: if policy.allow_all { 0 } else { LANDLOCK_HANDLED_FS_ALL },
        handled_access_net: if policy.allow_all { 0 } else { LANDLOCK_HANDLED_NET_ALL },
        _brand: alloc.brand(),
        path_rules: CompactVec::new(),
        net_port_rules: CompactVec::new(),
        strict_deny_paths: CompactVec::new(),
        requires_mount_ns_masking: policy.enforce_builtin_denies
            || !policy.fs_deny.is_empty()
            || !policy.proc_deny.is_empty(),
        requires_seccomp_metadata_filter: policy.enforce_builtin_denies
            || !policy.net_deny.is_empty()
            || (!policy.allow_all && !policy.net_allow.is_empty()),
    };
    let mut plan = LinearGuard::new(plan, |p: LandlockPlan<'id>| p.free(alloc));

    let erased = Erased::new(alloc.alloc());
    with alloc = erased.handle() {
        if !policy.allow_all {
            let paths = policy.fs_allow.as_slice().iter().map(|rule| {
                let access_rights = match rule.access {
                    FsAccess::Read => LANDLOCK_READ_MASK,
                    FsAccess::Write => LANDLOCK_WRITE_MASK,
                    FsAccess::ReadWrite => LANDLOCK_READ_MASK | LANDLOCK_WRITE_MASK,
                };
                Ok(LandlockPathRule { path: rule.canonical_prefix, access_rights })
            });
            // Bare executable names have no canonical path for Landlock.
            let executables = policy.proc_allow.as_slice().iter()
                .filter(|rule| rule.executable.as_str().starts_with('/'))
                .filter(|rule| policy.evaluate_proc(rule.executable.as_str()).is_ok())
                .map(|rule| {
                    let path = FixedPath::from_canonical(rule.executable.as_str())?;
                    Ok(LandlockPathRule { path, access_rights: LANDLOCK_ACCESS_FS_EXECUTE })
                });
            collect_rules(&mut plan.path_rules, paths.chain(executables))?;

            // A companion filter cannot grant a port Landlock already denied.
            // Delegate the entire direction, including any singleton rules.
            let right = |kind| match kind {
                NetKind::Connect => LANDLOCK_ACCESS_NET_CONNECT_TCP,
                NetKind::Listen => LANDLOCK_ACCESS_NET_BIND_TCP,
            };
            for rule in policy.net_allow.as_slice() {
                if rule.port.start != rule.port.end {
                    plan.handled_access_net &= !right(rule.kind);
                }
            }
            let handled = plan.handled_access_net;
            let ports = policy.net_allow.iter().filter_map(|rule| {
                let access_rights = right(rule.kind);
                if handled & access_rights == 0 {
                    return None;
                }
                Some(Ok(LandlockNetPortRule { port: rule.port.start, access_rights }))
            });
            collect_rules(&mut plan.net_port_rules, ports)?;
        }

        let shadow = if policy.enforce_builtin_denies {
            Some(FixedPath::from_canonical("/etc/shadow")?)
        } else {
            None
        };
        let denies = policy.fs_deny.as_slice().iter().map(|deny| deny.canonical_prefix);
        let denied_exec = policy.proc_deny.as_slice().iter()
            .filter(|rule| rule.executable.as_str().starts_with('/'))
            .map(|rule| Ok(FixedPath::from_canonical(rule.executable.as_str())?));
        collect_rules(
            &mut plan.strict_deny_paths,
            shadow.into_iter().chain(denies).map(Ok).chain(denied_exec),
        )?;
    }
    Ok(LinearGuard::dismiss(plan))
}

// Preserve first occurrence order even when several host patterns map to one port.
fn collect_rules<T: Copy + Ord>(
    out: &mut CompactVec<T>,
    rules: impl Iterator<Item = Result<T, CapError>>,
) -> Result<(), CapError> using alloc: Alloc<'_> {
    let mut seen = LinearGuard::new(BTreeSet::new(), |s: BTreeSet<T>| s.drop_with(alloc));
    for rule in rules {
        let rule = rule?;
        if out.len() >= MAX_POLICY_RULES_PER_SECTION && !seen.contains(&rule) {
            return Err(CapError::RuleLimitExceeded);
        }
        if !seen.try_insert(rule).map_err(|r| CapError::Alloc(r.why))? {
            continue;
        }
        out.try_push(rule).map_err(|r| CapError::Alloc(r.why))?;
    }
    Ok(())
}

/// Formats a [`LandlockPlan`] in deterministic human/audit text without `core::fmt`.
pub fn write_landlock_plan<P: Put + ?Sized>(plan: &LandlockPlan<'_>, out: &mut P) {
    let _ = out
        .str("landlock abi=v")
        .int(plan.abi_version)
        .str(" handled_fs=0x")
        .hex(plan.handled_access_fs)
        .str(" handled_net=0x")
        .hex(plan.handled_access_net)
        .byte(b'\n');
    for r in plan.path_rules() {
        let _ = out
            .str("  allow path=")
            .show(&r.path)
            .str(" rights=0x")
            .hex(r.access_rights)
            .byte(b'\n');
    }
    for r in plan.net_port_rules() {
        let _ = out
            .str("  allow tcp_port=")
            .int(r.port)
            .str(" rights=0x")
            .hex(r.access_rights)
            .byte(b'\n');
    }
    for d in plan.strict_deny_paths() {
        let _ = out.str("  mask_deny path=").show(d).byte(b'\n');
    }
}

#[cfg(test)]
#[test]
fn os_profiles_preserve_denials_and_require_host_filtering() {
    use crate::policy::{FixedHost, NetRule, PortRange, ProcRule};
    use crate::tests::{ok, run_leak_checked};
    use blaze_own::FixedString;

    run_leak_checked(|alloc| {
        let mut policy = LinearGuard::new(
            CapabilityPolicy::pure_dependency(),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        let exe = ok(ProcRule::new("/bin/tool"));
        ok(policy.allow_proc(exe, alloc));
        ok(policy.deny_proc(exe, alloc));
        ok(policy.allow_net(
            NetRule::new(NetKind::Listen, HostPattern::LoopbackOnly, PortRange::any()),
            alloc,
        ));
        let suffix = HostPattern::SuffixDomain(ok(FixedHost::from_suffix_domain("example.org")));
        let host = HostPattern::ExactHost(ok(FixedHost::from_host("::1")));
        ok(policy.allow_net(NetRule::new(NetKind::Connect, suffix, PortRange::single(80)), alloc));
        ok(policy.allow_net(NetRule::new(NetKind::Connect, host, PortRange::single(80)), alloc));
        let mut sbpl = FixedString::<2048>::new();
        synthesize_macos_seatbelt(&policy, &mut sbpl);
        assert!(sbpl.as_str().contains("\"example.org:80\""));
        assert!(sbpl.as_str().contains("\"*.example.org:80\""));
        assert!(sbpl.as_str().contains("\"[::1]:80\""));
        assert!(sbpl.as_str().contains("localhost:1-65535"));
        assert!(sbpl.as_str().contains("169.254.170.2:*"));
        assert!(sbpl.as_str().contains(r"/\.env(\.[^/]*)?(/|$)"));

        policy.enforce_builtin_denies = false;
        let plan = LinearGuard::new(ok(synthesize_linux_landlock(&policy, alloc)), |p| p.free(alloc));
        assert!(plan.handled_access_fs == 0x7fff);
        assert!(plan.handled_access_net == LANDLOCK_ACCESS_NET_CONNECT_TCP);
        assert!(plan.net_port_rules().len() == 1);
        assert!(plan.net_port_rules()[0].port == 80);
        assert!(plan.requires_seccomp_metadata_filter);
        assert!(plan.requires_mount_ns_masking);
        assert!(plan.path_rules().is_empty());
        assert!(plan.strict_deny_paths()[0].as_str() == "/bin/tool");
    });
}
