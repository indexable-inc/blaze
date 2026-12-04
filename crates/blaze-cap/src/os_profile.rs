//! Tier-2 native C FFI OS confinement synthesizers (`synthesize_macos_seatbelt` and
//! `synthesize_linux_landlock`).
//!
//! Pure safe Rust runs directly inside Lean-4 SFI + [`crate::CapabilityBroker`] with zero OS
//! sandbox overhead. These pure sans-IO compilers synthesize minimal macOS Seatbelt SBPL profiles
//! and Linux Landlock ABI v4 path/port plans strictly for Tier-2 binaries that link unverified
//! native C FFI.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{BrandedAlloc, DropWith, UnmanagedVec};
use blaze_text::{Put, Show, Writes};

use crate::policy::{
    CapError, CapabilityPolicy, FixedPath, FsAccess, HostPattern, NetKind, push_unique,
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
const LANDLOCK_HANDLED_FS_ALL: u64 =
    LANDLOCK_READ_MASK | LANDLOCK_WRITE_MASK | LANDLOCK_ACCESS_FS_EXECUTE;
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
                    write_sbpl_escaped(h.as_str(), out);
                    let _ = out.byte(b':');
                    write_sbpl_port(rule.port.start, rule.port.end, out);
                    let _ = out.str("\"))\n");
                }
                HostPattern::SuffixDomain(s) => {
                    let _ = out
                        .str("(allow ")
                        .str(dir)
                        .str(" (")
                        .str(scope)
                        .str(" tcp \"*.");
                    write_sbpl_escaped(s.as_str(), out);
                    let _ = out.byte(b':');
                    write_sbpl_port(rule.port.start, rule.port.end, out);
                    let _ = out.str("\"))\n");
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
        let _ = out.str("(deny file-read* file-write* (regex #\"/\\.env(\\.[^/]*)?$\"))\n");
        let _ = out.str("(deny network-outbound (remote ip \"169.254.169.254:*\"))\n");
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
                write_sbpl_escaped(h.as_str(), out);
                let _ = out.byte(b':');
                write_sbpl_port(rule.port.start, rule.port.end, out);
                let _ = out.str("\"))\n");
            }
            HostPattern::SuffixDomain(s) => {
                let _ = out.str("(deny ").str(dir).str(" (").str(scope).str(" tcp \"*.");
                write_sbpl_escaped(s.as_str(), out);
                let _ = out.byte(b':');
                write_sbpl_port(rule.port.start, rule.port.end, out);
                let _ = out.str("\"))\n");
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

fn write_sbpl_port<P: Put + ?Sized>(start: u16, end: u16, out: &mut P) {
    if start == 1 && end == 65535 {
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
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct LandlockPathRule {
    pub path: FixedPath,
    pub access_rights: u64,
}

/// One Linux Landlock `LANDLOCK_RULE_NET_PORT` rule (ABI v4).
#[derive(Clone, Copy, PartialEq, Eq)]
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
    pub path_rules: UnmanagedVec<'id, LandlockPathRule>,
    pub net_port_rules: UnmanagedVec<'id, LandlockNetPortRule>,
    pub strict_deny_paths: UnmanagedVec<'id, FixedPath>,
    pub requires_mount_ns_masking: bool,
    pub requires_seccomp_metadata_filter: bool,
}

impl<'id> LandlockPlan<'id> {
    /// Frees all rule vectors in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.path_rules.free(alloc);
        self.net_port_rules.free(alloc);
        self.strict_deny_paths.free(alloc);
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
    let mut plan = LandlockPlan {
        abi_version: LANDLOCK_ABI_VERSION,
        handled_access_fs: if policy.allow_all { 0 } else { LANDLOCK_HANDLED_FS_ALL },
        handled_access_net: if policy.allow_all { 0 } else { LANDLOCK_HANDLED_NET_ALL },
        path_rules: UnmanagedVec::new(),
        net_port_rules: UnmanagedVec::new(),
        strict_deny_paths: UnmanagedVec::new(),
        requires_mount_ns_masking: policy.enforce_builtin_denies || !policy.fs_deny.is_empty(),
        requires_seccomp_metadata_filter: policy.enforce_builtin_denies
            || !policy.net_deny.is_empty(),
    };

    let res = (|| -> Result<(), CapError> {
        if !policy.allow_all {
            for rule in policy.fs_allow.as_slice() {
                let rights = match rule.access {
                    FsAccess::Read => LANDLOCK_READ_MASK,
                    FsAccess::Write => LANDLOCK_WRITE_MASK,
                    FsAccess::ReadWrite => LANDLOCK_READ_MASK | LANDLOCK_WRITE_MASK,
                };
                push_unique(
                    &mut plan.path_rules,
                    LandlockPathRule { path: rule.canonical_prefix, access_rights: rights },
                    alloc,
                )?;
            }
            for rule in policy.proc_allow.as_slice() {
                if let Ok(path) = FixedPath::from_canonical(rule.executable.as_str()) {
                    push_unique(
                        &mut plan.path_rules,
                        LandlockPathRule { path, access_rights: LANDLOCK_ACCESS_FS_EXECUTE },
                        alloc,
                    )?;
                }
            }
            // Emit exact port rules for single-port net rules (bounded ranges expand only if
            // single-port; wider port ranges are enforced by the companion seccomp/netfilter step).
            for rule in policy.net_allow.as_slice() {
                if rule.port.start == rule.port.end {
                    let rights = match rule.kind {
                        NetKind::Connect => LANDLOCK_ACCESS_NET_CONNECT_TCP,
                        NetKind::Listen => LANDLOCK_ACCESS_NET_BIND_TCP,
                    };
                    push_unique(
                        &mut plan.net_port_rules,
                        LandlockNetPortRule { port: rule.port.start, access_rights: rights },
                        alloc,
                    )?;
                }
            }
        }

        if policy.enforce_builtin_denies {
            if let Ok(shadow) = FixedPath::from_canonical("/etc/shadow") {
                push_unique(&mut plan.strict_deny_paths, shadow, alloc)?;
            }
        }
        for deny in policy.fs_deny.as_slice() {
            push_unique(&mut plan.strict_deny_paths, deny.canonical_prefix, alloc)?;
        }
        Ok(())
    })();

    match res {
        Ok(()) => Ok(plan),
        Err(e) => {
            plan.free(alloc);
            Err(e)
        }
    }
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
    for r in plan.path_rules.as_slice() {
        let _ = out
            .str("  allow path=")
            .show(&r.path)
            .str(" rights=0x")
            .hex(r.access_rights)
            .byte(b'\n');
    }
    for r in plan.net_port_rules.as_slice() {
        let _ = out
            .str("  allow tcp_port=")
            .int(r.port)
            .str(" rights=0x")
            .hex(r.access_rights)
            .byte(b'\n');
    }
    for d in plan.strict_deny_paths.as_slice() {
        let _ = out.str("  mask_deny path=").show(d).byte(b'\n');
    }
}
