//! Monotone capability attenuation (`CapabilityPolicy::attenuate`), per-crate isolation
//! (`CrateCapabilityTable`), the sans-IO PAL hostcall broker (`CapabilityBroker`) returning
//! Rule-74 unforgeable [`CapGrant`] tokens, and zero-`core::fmt` actionable denial formatting
//! (`write_cap_denied` via `blaze_text::Put`/`Show`).

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{
    BrandedAlloc, DropWith, Erased, LinearGuard,
    cap::{BTreeSet, CompactVec},
    replace_linear,
};
use blaze_text::{Put, Show, Writes};

use crate::plant::CapPlant;
use crate::policy::{
    CapError, CapSet, CapabilityPolicy, EnvDenyCause, FixedHost, FixedName, FixedPath, FsAccess,
    FsDenyCause, FsRule, NetDenyCause, NetKind, NetRule, PathError, ProcDenyCause, ResourceLimits,
    SensitivePathKind, push_unique,
};

/// Dense typed crate identifier passed from Lean-4 SFI `x23` PAL hostcalls.
#[blaze::no_auto]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct CrateId(pub u32);

impl CrateId {
    /// Reserved identifier for the root binary/entry crate (`main`).
    pub const ROOT: Self = Self(0);

    /// Returns the underlying dense crate index.
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }
}

impl Show for CrateId {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let _ = out.str("crate #").int(self.0);
    }
}

/// Category of an authorized hostcall grant.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum CapGrantKind {
    /// Filesystem operation permitted for the requested access mode.
    Fs(FsAccess),
    /// Network operation permitted for the requested kind and port.
    Net { kind: NetKind, port: u16 },
    /// Environment variable read permitted.
    Env,
    /// Subprocess spawn permitted.
    Proc,
}

/// Rule-74 unforgeable proof token returned by [`CapabilityBroker`].
///
/// Hostcall drivers MUST require a `CapGrant` before issuing any OS syscall. Because all fields
/// are private and no public constructor exists, a `CapGrant` can only be minted after the broker
/// has checked the calling crate's attenuated policy.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct CapGrant {
    crate_id: CrateId,
    kind: CapGrantKind,
    audit_seq: u64,
}

impl CapGrant {
    #[inline]
    const fn mint(crate_id: CrateId, kind: CapGrantKind, audit_seq: u64) -> Self {
        Self { crate_id, kind, audit_seq }
    }

    /// The crate that received this capability grant.
    #[inline]
    pub const fn crate_id(self) -> CrateId {
        self.crate_id
    }

    /// The category of operation authorized by this grant.
    #[inline]
    pub const fn kind(self) -> CapGrantKind {
        self.kind
    }

    /// Monotonic audit sequence number issued by the broker.
    #[inline]
    pub const fn audit_seq(self) -> u64 {
        self.audit_seq
    }
}

/// The exact hostcall operation that was blocked.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BlockedOp {
    Fs { access: FsAccess, path: FixedPath },
    Net { kind: NetKind, host: FixedHost, port: u16 },
    Env { var: FixedName },
    Proc { exe: FixedName },
}

/// Exact structured reason a capability request was denied.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DenyReason {
    /// Operation was not covered by any allow rule.
    NotAllowed,
    /// Blocked by an explicit deny rule (deny always beats allow).
    ExplicitDenyRule,
    /// Blocked by built-in sensitive path protection (`~/.ssh`, `~/.aws`, `~/.gnupg`, `~/.kube`,
    /// `/etc/shadow`, `.env`).
    SensitivePathDenied(SensitivePathKind),
    /// Path was relative, contained `..`/`.` segments, `//`, trailing `/`, or control bytes.
    NonCanonicalPath,
    /// Host literal failed canonical validation.
    InvalidHost(PathError),
    /// Blocked by built-in cloud metadata endpoint protection (`169.254.169.254`,
    /// `fd00:ec2::254`, `metadata.google.internal`).
    CloudMetadataIpDenied,
    /// Blocked by built-in secret-looking environment variable heuristic (`*_KEY`, `*_TOKEN`,
    /// `*_SECRET`, `AWS_*`).
    SecretEnvVarDenied,
    /// Calling crate is an isolated transitive dependency defaulting to `pure_dependency` (ZERO
    /// capabilities).
    PureDependencyIsolated,
}

impl Show for DenyReason {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::NotAllowed => {
                let _ = out.str("not permitted by active capability policy");
            }
            Self::ExplicitDenyRule => {
                let _ = out.str("blocked by explicit deny rule (deny always beats allow)");
            }
            Self::SensitivePathDenied(kind) => {
                let _ = out.str("blocked by built-in sensitive path protection (").show(kind).str(")");
            }
            Self::NonCanonicalPath => {
                let _ = out.str("path is non-canonical or contains traversal ('..'/'.')");
            }
            Self::InvalidHost(cause) => {
                let _ = out.str("host is empty or malformed: ").show(cause);
            }
            Self::CloudMetadataIpDenied => {
                let _ = out.str("blocked by built-in cloud metadata endpoint protection");
            }
            Self::SecretEnvVarDenied => {
                let _ = out.str("secret-looking environment variable denied unless explicitly allowlisted");
            }
            Self::PureDependencyIsolated => {
                let _ = out.str("transitive dependency defaults to pure_dependency (zero capabilities)");
            }
        }
    }
}

/// Actionable structured capability denial returned by [`CapabilityBroker`].
///
/// Formats with zero `core::fmt` via [`write_cap_denied`] or [`Show`].
#[blaze::no_auto]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CapDenied {
    pub crate_id: CrateId,
    pub crate_name: FixedName,
    pub op: BlockedOp,
    pub reason: DenyReason,
}

impl Show for CapDenied {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        write_cap_denied(self, out);
    }
}

/// Zero-`core::fmt` actionable denial formatter writing into any `blaze_text::Put` sink.
///
/// Prints:
/// 1. Exact offending crate name and `CrateId`
/// 2. Exact blocked operation and denial reason
/// 3. Exact CLI flag (`--allow-read=...`, `--allow-write=...`, `--allow-net=...`,
///    `--allow-env=...`, `--allow-proc=...`) AND `Cargo.toml` `[capabilities]` entry to allow it.
pub fn write_cap_denied<P: Put + ?Sized>(denied: &CapDenied, out: &mut P) {
    let _ = out
        .str("capability denied for crate '")
        .show(&denied.crate_name)
        .str("' (")
        .show(&denied.crate_id)
        .str("): ");

    match &denied.op {
        BlockedOp::Fs { access, path } => {
            let _ = out.str("filesystem ").show(access).str(" '").show(path).str("'");
        }
        BlockedOp::Net { kind, host, port } => {
            let _ = out.str("network ").show(kind).str(" '").show(host).byte(b':').int(*port).str("'");
        }
        BlockedOp::Env { var } => {
            let _ = out.str("environment read '").show(var).str("'");
        }
        BlockedOp::Proc { exe } => {
            let _ = out.str("subprocess spawn '").show(exe).str("'");
        }
    }

    let _ = out.str("\n  reason: ").show(&denied.reason);

    // Emit actionable CLI flag and Cargo.toml `[capabilities]` guidance.
    match &denied.op {
        BlockedOp::Fs { access, path } => {
            if denied.reason == DenyReason::NonCanonicalPath {
                let _ = out.str("\n  fix: canonicalize the path (remove '..'/'.' and trailing '/') before requesting access");
                return;
            }
            let _ = out.str("\n  cli: ");
            match access {
                FsAccess::Read => {
                    let _ = out.str("--allow-read=").show(path);
                }
                FsAccess::Write => {
                    let _ = out.str("--allow-write=").show(path);
                }
                FsAccess::ReadWrite => {
                    let _ = out.str("--allow-read=").show(path).str(" --allow-write=").show(path);
                }
            }
            let _ = out.str("\n  manifest: [capabilities");
            if denied.crate_id != CrateId::ROOT {
                let _ = out.byte(b'.').show(&denied.crate_name);
            }
            let key = match access {
                FsAccess::Read => "fs_read",
                FsAccess::Write => "fs_write",
                FsAccess::ReadWrite => "fs_read_write",
            };
            let _ = out.str("] ").str(key).str(" = [\"").show(path).str("\"]");
        }
        BlockedOp::Net { kind, host, port } => {
            let flag = match kind {
                NetKind::Connect => "--allow-net=",
                NetKind::Listen => "--allow-net-listen=",
            };
            let key = match kind {
                NetKind::Connect => "net_connect",
                NetKind::Listen => "net_listen",
            };
            let _ = out.str("\n  cli: ").str(flag).show(host).byte(b':').int(*port);
            let _ = out.str("\n  manifest: [capabilities");
            if denied.crate_id != CrateId::ROOT {
                let _ = out.byte(b'.').show(&denied.crate_name);
            }
            let _ = out
                .str("] ")
                .str(key)
                .str(" = [\"")
                .show(host)
                .byte(b':')
                .int(*port)
                .str("\"]");
        }
        BlockedOp::Env { var } => {
            let _ = out.str("\n  cli: --allow-env=").show(var);
            let _ = out.str("\n  manifest: [capabilities");
            if denied.crate_id != CrateId::ROOT {
                let _ = out.byte(b'.').show(&denied.crate_name);
            }
            let _ = out.str("] env = [\"").show(var).str("\"]");
        }
        BlockedOp::Proc { exe } => {
            let _ = out.str("\n  cli: --allow-proc=").show(exe);
            let _ = out.str("\n  manifest: [capabilities");
            if denied.crate_id != CrateId::ROOT {
                let _ = out.byte(b'.').show(&denied.crate_name);
            }
            let _ = out.str("] proc = [\"").show(exe).str("\"]");
        }
    }
}

impl<'id> CapabilityPolicy<'id> {
    /// Computes the **exact set-theoretic intersection** (`self ∩ requested`) so a child process,
    /// embedded `.blzcap` binary, or dependency crate can **ONLY narrow**, NEVER widen
    /// capabilities.
    ///
    /// Monotone attenuation guarantee: for EVERY probe `p`, if `self` denies `p` OR `requested`
    /// denies `p`, then `self.attenuate(requested)` denies `p`.
    pub fn attenuate<A: Allocator>(
        &self,
        requested: &Self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, CapError> {
        self.attenuate_planted(requested, alloc, CapPlant::None)
    }

    /// Planted-bug-aware variant of [`Self::attenuate`] for DST oracle controls.
    pub fn attenuate_planted<A: Allocator>(
        &self,
        requested: &Self,
        alloc: &BrandedAlloc<'id, A>,
        plant: CapPlant,
    ) -> Result<Self, CapError> {
        if plant.active(CapPlant::AttenuateUnionInsteadOfIntersection) {
            return self.attenuate_planted_union(requested, alloc);
        }

        let out = Self {
            allow_all: self.allow_all && requested.allow_all,
            enforce_builtin_denies: self.enforce_builtin_denies || requested.enforce_builtin_denies,
            allow_stdio: self.allow_stdio && requested.allow_stdio,
            allow_monotonic_clock: self.allow_monotonic_clock && requested.allow_monotonic_clock,
            allow_deterministic_rng: self.allow_deterministic_rng
                && requested.allow_deterministic_rng,
            limits: self.limits.attenuate(requested.limits),
            ..Self::pure_dependency()
        };
        let mut out = LinearGuard::new(out, |p: Self| p.free(alloc));

        // Denies ALWAYS union: any deny in parent OR child stays denied.
        for &r in self.fs_deny.as_slice() {
            push_unique(&mut out.fs_deny, r, alloc)?;
        }
        for &r in requested.fs_deny.as_slice() {
            push_unique(&mut out.fs_deny, r, alloc)?;
        }
        for &r in self.net_deny.as_slice() {
            push_unique(&mut out.net_deny, r, alloc)?;
        }
        for &r in requested.net_deny.as_slice() {
            push_unique(&mut out.net_deny, r, alloc)?;
        }
        for &r in self.env_deny.as_slice() {
            push_unique(&mut out.env_deny, r, alloc)?;
        }
        for &r in requested.env_deny.as_slice() {
            push_unique(&mut out.env_deny, r, alloc)?;
        }
        for &r in self.proc_deny.as_slice() {
            push_unique(&mut out.proc_deny, r, alloc)?;
        }
        for &r in requested.proc_deny.as_slice() {
            push_unique(&mut out.proc_deny, r, alloc)?;
        }

        // FS allow exact intersection.
        match (self.allow_all, requested.allow_all) {
            (true, true) => {}
            (true, false) => {
                for &r in requested.fs_allow.as_slice() {
                    push_unique(&mut out.fs_allow, r, alloc)?;
                }
            }
            (false, true) => {
                for &r in self.fs_allow.as_slice() {
                    push_unique(&mut out.fs_allow, r, alloc)?;
                }
            }
            (false, false) => {
                // Many pairs can produce the same intersection. Index results
                // so deduplication does not add a third linear scan per pair.
                let erased = Erased::new(alloc.alloc());
                let mut seen = LinearGuard::new(BTreeSet::new(), |s: BTreeSet<FsRule>| {
                    s.drop_with(erased.handle())
                });
                for r1 in self.fs_allow.as_slice() {
                    for r2 in requested.fs_allow.as_slice() {
                        if let Some(inter) = r1.intersect(r2, plant) {
                            let fresh = with alloc = erased.handle() {
                                seen.try_insert(inter).map_err(|r| CapError::Alloc(r.why))?
                            };
                            if fresh {
                                out.fs_allow.try_extend_from_slice(alloc, &[inter])?;
                            }
                        }
                    }
                }
            }
        }

        // Net allow exact intersection.
        match (self.allow_all, requested.allow_all) {
            (true, true) => {}
            (true, false) => {
                for &r in requested.net_allow.as_slice() {
                    push_unique(&mut out.net_allow, r, alloc)?;
                }
            }
            (false, true) => {
                for &r in self.net_allow.as_slice() {
                    push_unique(&mut out.net_allow, r, alloc)?;
                }
            }
            (false, false) => {
                let erased = Erased::new(alloc.alloc());
                let mut seen = LinearGuard::new(BTreeSet::new(), |s: BTreeSet<NetRule>| {
                    s.drop_with(erased.handle())
                });
                for r1 in self.net_allow.as_slice() {
                    for r2 in requested.net_allow.as_slice() {
                        if let Some(inter) = r1.intersect(r2) {
                            let fresh = with alloc = erased.handle() {
                                seen.try_insert(inter).map_err(|r| CapError::Alloc(r.why))?
                            };
                            if fresh {
                                out.net_allow.try_extend_from_slice(alloc, &[inter])?;
                            }
                        }
                    }
                }
            }
        }

        // Env allow exact intersection (preserving explicit secret-env allowlists when both
        // parent and child allow the variable).
        match (self.allow_all, requested.allow_all) {
            (true, true) => {
                for &r in self.env_allow.as_slice() {
                    if requested.evaluate_env(r.var_name.as_str()).is_ok() {
                        push_unique(&mut out.env_allow, r, alloc)?;
                    }
                }
                for &r in requested.env_allow.as_slice() {
                    if self.evaluate_env(r.var_name.as_str()).is_ok() {
                        push_unique(&mut out.env_allow, r, alloc)?;
                    }
                }
            }
            (true, false) => {
                for &r in requested.env_allow.as_slice() {
                    if self.evaluate_env(r.var_name.as_str()).is_ok() {
                        push_unique(&mut out.env_allow, r, alloc)?;
                    }
                }
            }
            (false, true) => {
                for &r in self.env_allow.as_slice() {
                    if requested.evaluate_env(r.var_name.as_str()).is_ok() {
                        push_unique(&mut out.env_allow, r, alloc)?;
                    }
                }
            }
            (false, false) => {
                for &r1 in self.env_allow.as_slice() {
                    if requested.env_allow.as_slice().contains(&r1) {
                        push_unique(&mut out.env_allow, r1, alloc)?;
                    }
                }
            }
        }

        // Proc allow exact intersection.
        match (self.allow_all, requested.allow_all) {
            (true, true) => {}
            (true, false) => {
                for &r in requested.proc_allow.as_slice() {
                    push_unique(&mut out.proc_allow, r, alloc)?;
                }
            }
            (false, true) => {
                for &r in self.proc_allow.as_slice() {
                    push_unique(&mut out.proc_allow, r, alloc)?;
                }
            }
            (false, false) => {
                for &r1 in self.proc_allow.as_slice() {
                    if requested.proc_allow.as_slice().contains(&r1) {
                        push_unique(&mut out.proc_allow, r1, alloc)?;
                    }
                }
            }
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// Deliberately broken union attenuation for the `AttenuateUnionInsteadOfIntersection`
    /// planted-bug control.
    fn attenuate_planted_union<A: Allocator>(
        &self,
        requested: &Self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, CapError> {
        let out = Self {
            allow_all: self.allow_all || requested.allow_all,
            enforce_builtin_denies: self.enforce_builtin_denies && requested.enforce_builtin_denies,
            allow_stdio: self.allow_stdio || requested.allow_stdio,
            allow_monotonic_clock: self.allow_monotonic_clock || requested.allow_monotonic_clock,
            allow_deterministic_rng: self.allow_deterministic_rng
                || requested.allow_deterministic_rng,
            limits: ResourceLimits {
                max_memory_bytes: self.limits.max_memory_bytes.max(requested.limits.max_memory_bytes),
                max_fuel: self.limits.max_fuel.max(requested.limits.max_fuel),
                max_open_fds: self.limits.max_open_fds.max(requested.limits.max_open_fds),
            },
            ..Self::pure_dependency()
        };
        let mut out = LinearGuard::new(out, |p: Self| p.free(alloc));
        for &r in self.fs_allow.as_slice() {
            push_unique(&mut out.fs_allow, r, alloc)?;
        }
        for &r in requested.fs_allow.as_slice() {
            push_unique(&mut out.fs_allow, r, alloc)?;
        }
        for &r in self.net_allow.as_slice() {
            push_unique(&mut out.net_allow, r, alloc)?;
        }
        for &r in requested.net_allow.as_slice() {
            push_unique(&mut out.net_allow, r, alloc)?;
        }
        for &r in self.env_allow.as_slice() {
            push_unique(&mut out.env_allow, r, alloc)?;
        }
        for &r in requested.env_allow.as_slice() {
            push_unique(&mut out.env_allow, r, alloc)?;
        }
        for &r in self.proc_allow.as_slice() {
            push_unique(&mut out.proc_allow, r, alloc)?;
        }
        for &r in requested.proc_allow.as_slice() {
            push_unique(&mut out.proc_allow, r, alloc)?;
        }
        Ok(LinearGuard::dismiss(out))
    }
}

/// One registered crate entry inside [`CrateCapabilityTable`].
#[blaze::linear]
struct CratePolicyEntry<'id> {
    crate_id: CrateId,
    crate_name: FixedName,
    policy: CapabilityPolicy<'id>,
}

/// Per-crate capability isolation table mapping [`CrateId`] -> [`CapabilityPolicy`].
///
/// Every transitive dependency defaults to [`CapabilityPolicy::pure_dependency`] (no host
/// access) unless explicitly granted an attenuated subset of the root crate's policy.
#[blaze::linear]
pub struct CrateCapabilityTable<'id> {
    root_crate: CrateId,
    root_name: FixedName,
    root_policy: CapabilityPolicy<'id>,
    entries: CompactVec<CratePolicyEntry<'id>>,
    default_dep_policy: CapabilityPolicy<'id>,
}

impl<'id> CrateCapabilityTable<'id> {
    /// Creates a table anchored on `root_crate` (`root_name`) with `root_policy`.
    /// Any unregistered dependency crate receives `CapabilityPolicy::pure_dependency()`.
    pub fn new(
        root_crate: CrateId,
        root_name: &str,
        root_policy: CapabilityPolicy<'id>,
    ) -> Result<Self, (CapabilityPolicy<'id>, CapError)> {
        let name = match FixedName::from_name(root_name) {
            Ok(n) => n,
            Err(e) => return Err((root_policy, CapError::InvalidInput(e))),
        };
        Ok(Self::from_root(root_crate, name, root_policy))
    }

    fn from_root(
        root_crate: CrateId,
        root_name: FixedName,
        root_policy: CapabilityPolicy<'id>,
    ) -> Self {
        let mut default_dep_policy = CapabilityPolicy::pure_dependency();
        default_dep_policy.limits = default_dep_policy.limits.attenuate(root_policy.limits);
        Self {
            root_crate,
            root_name,
            root_policy,
            entries: CompactVec::new(),
            default_dep_policy,
        }
    }

    /// Registers a dependency crate name with no host access (`pure_dependency()`) so denial
    /// diagnostics name the exact crate (e.g. `serde_json`).
    pub fn register_pure_dependency<A: Allocator>(
        &mut self,
        crate_id: CrateId,
        crate_name: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CapError> {
        let empty = LinearGuard::new(CapabilityPolicy::pure_dependency(), |p: CapabilityPolicy<'id>| p.free(alloc));
        self.grant_crate_attenuated(crate_id, crate_name, &empty, alloc)
    }

    /// Grants `crate_id` the **monotonically attenuated intersection** of `self.root_policy` and
    /// `requested`. A dependency crate can NEVER receive capabilities outside `self.root_policy`.
    pub fn grant_crate_attenuated<A: Allocator>(
        &mut self,
        crate_id: CrateId,
        crate_name: &str,
        requested: &CapabilityPolicy<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CapError> {
        let name = FixedName::from_name(crate_name)?;
        let attenuated = LinearGuard::new(
            self.root_policy.attenuate(requested, alloc)?,
            |p: CapabilityPolicy<'id>| p.free(alloc),
        );
        if crate_id == self.root_crate {
            // Stage every intersection before publishing the narrower root. A failed
            // allocation must leave the old root and its grants together.
            let mut next = LinearGuard::new(
                Self::from_root(crate_id, name, LinearGuard::dismiss(attenuated)),
                |t: Self| t.free(alloc),
            );
            let erased = Erased::new(alloc.alloc());
            with alloc = erased.handle() {
                next.entries.try_reserve(self.entries.len())?;
            }
            for entry in self.entries.as_slice() {
                let policy = next.root_policy.attenuate(&entry.policy, alloc)?;
                with alloc = erased.handle() {
                    next.entries.push(CratePolicyEntry {
                        crate_id: entry.crate_id,
                        crate_name: entry.crate_name,
                        policy,
                    });
                }
            }
            let old = replace_linear(self, LinearGuard::dismiss(next));
            old.free(alloc);
            return Ok(());
        }
        // Replace existing entry if already registered.
        for entry in self.entries.as_mut_slice() {
            if entry.crate_id == crate_id {
                let old = replace_linear(&mut entry.policy, LinearGuard::dismiss(attenuated));
                old.free(alloc);
                entry.crate_name = name;
                return Ok(());
            }
        }
        // Reserve while the policy is guarded, so a failed allocation cannot strand it.
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.entries.try_reserve(1)?;
            self.entries.push(CratePolicyEntry {
                crate_id,
                crate_name: name,
                policy: LinearGuard::dismiss(attenuated),
            });
        }
        Ok(())
    }

    /// Looks up `(crate_name, &CapabilityPolicy)` for `crate_id`, falling back to
    /// `pure_dependency()` for unregistered transitive dependencies.
    pub fn lookup(&self, crate_id: CrateId) -> (FixedName, &CapabilityPolicy<'id>) {
        if crate_id == self.root_crate {
            return (self.root_name, &self.root_policy);
        }
        for entry in self.entries.as_slice() {
            if entry.crate_id == crate_id {
                return (entry.crate_name, &entry.policy);
            }
        }
        (FixedName::for_denial_display("<unknown-dep>"), &self.default_dep_policy)
    }

    /// Returns the root crate's policy.
    #[inline]
    pub const fn root_policy(&self) -> &CapabilityPolicy<'id> {
        &self.root_policy
    }

    /// Frees the root policy and every registered crate policy in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let root = LinearGuard::new(self.root_policy, |p: CapabilityPolicy<'id>| p.free(alloc));
        let default_dep = LinearGuard::new(self.default_dep_policy, |p: CapabilityPolicy<'id>| p.free(alloc));
        self.entries.drop_with_fn(alloc.alloc(), |entry| entry.policy.free(alloc));
        drop(root);
        drop(default_dep);
    }
}

impl<'id, 'a, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CrateCapabilityTable<'id> {
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Sans-IO capability broker invoked directly by Blaze's Lean-4 SFI `x23` PAL hostcalls.
///
/// Each hostcall evaluates the calling crate's effective policy and either mints an
/// unforgeable Rule-74 [`CapGrant`] token or returns a structured actionable [`CapDenied`].
#[blaze::linear]
pub struct CapabilityBroker<'id> {
    table: CrateCapabilityTable<'id>,
    grants_issued: u64,
    denials_recorded: u64,
}

impl<'id> CapabilityBroker<'id> {
    /// Wraps a [`CrateCapabilityTable`] in a fresh broker.
    #[inline]
    pub const fn new(table: CrateCapabilityTable<'id>) -> Self {
        Self { table, grants_issued: 0, denials_recorded: 0 }
    }

    /// Number of [`CapGrant`] tokens issued so far.
    #[inline]
    pub const fn grants_issued(&self) -> u64 {
        self.grants_issued
    }

    /// Number of denied requests recorded so far.
    #[inline]
    pub const fn denials_recorded(&self) -> u64 {
        self.denials_recorded
    }

    /// Read-only access to the underlying crate capability table.
    #[inline]
    pub const fn table(&self) -> &CrateCapabilityTable<'id> {
        &self.table
    }

    /// Mutable access to the underlying crate capability table.
    #[inline]
    pub fn table_mut(&mut self) -> &mut CrateCapabilityTable<'id> {
        &mut self.table
    }

    /// Checks declared domains without issuing a hostcall grant or changing counters.
    pub fn check_using_caps(&self, crate_id: CrateId, required: CapSet) -> Result<(), CapSet> {
        let (_, policy) = self.table.lookup(crate_id);
        policy.permits_caps(required)
    }

    /// Checks a filesystem hostcall for `crate_id`.
    pub fn check_fs(
        &mut self,
        crate_id: CrateId,
        access: FsAccess,
        canonical_path: &str,
    ) -> Result<CapGrant, CapDenied> {
        self.check_fs_planted(crate_id, access, canonical_path, CapPlant::None)
    }

    /// Planted-bug-aware variant of [`Self::check_fs`].
    pub fn check_fs_planted(
        &mut self,
        crate_id: CrateId,
        access: FsAccess,
        canonical_path: &str,
        plant: CapPlant,
    ) -> Result<CapGrant, CapDenied> {
        let (crate_name, policy) = self.table.lookup(crate_id);
        match policy.evaluate_fs(access, canonical_path, plant) {
            Ok(()) => {
                self.grants_issued = self.grants_issued.saturating_add(1);
                Ok(CapGrant::mint(crate_id, CapGrantKind::Fs(access), self.grants_issued))
            }
            Err(cause) => {
                self.denials_recorded = self.denials_recorded.saturating_add(1);
                let reason = match cause {
                    FsDenyCause::NonCanonicalPath => DenyReason::NonCanonicalPath,
                    FsDenyCause::SensitivePath(k) => DenyReason::SensitivePathDenied(k),
                    FsDenyCause::ExplicitDeny => DenyReason::ExplicitDenyRule,
                    FsDenyCause::NotAllowed => {
                        if policy.is_pure_dependency() {
                            DenyReason::PureDependencyIsolated
                        } else {
                            DenyReason::NotAllowed
                        }
                    }
                };
                Err(CapDenied {
                    crate_id,
                    crate_name,
                    op: BlockedOp::Fs { access, path: FixedPath::for_denial_display(canonical_path) },
                    reason,
                })
            }
        }
    }

    /// Checks a network hostcall for `crate_id`.
    pub fn check_net(
        &mut self,
        crate_id: CrateId,
        kind: NetKind,
        host: &str,
        port: u16,
    ) -> Result<CapGrant, CapDenied> {
        self.check_net_planted(crate_id, kind, host, port, CapPlant::None)
    }

    /// Planted-bug-aware variant of [`Self::check_net`].
    pub fn check_net_planted(
        &mut self,
        crate_id: CrateId,
        kind: NetKind,
        host: &str,
        port: u16,
        plant: CapPlant,
    ) -> Result<CapGrant, CapDenied> {
        let (crate_name, policy) = self.table.lookup(crate_id);
        match policy.evaluate_net(kind, host, port, plant) {
            Ok(()) => {
                self.grants_issued = self.grants_issued.saturating_add(1);
                Ok(CapGrant::mint(crate_id, CapGrantKind::Net { kind, port }, self.grants_issued))
            }
            Err(cause) => {
                self.denials_recorded = self.denials_recorded.saturating_add(1);
                let reason = match cause {
                    NetDenyCause::InvalidHost(cause) => DenyReason::InvalidHost(cause),
                    NetDenyCause::CloudMetadataIp => DenyReason::CloudMetadataIpDenied,
                    NetDenyCause::ExplicitDeny => DenyReason::ExplicitDenyRule,
                    NetDenyCause::NotAllowed => {
                        if policy.is_pure_dependency() {
                            DenyReason::PureDependencyIsolated
                        } else {
                            DenyReason::NotAllowed
                        }
                    }
                };
                Err(CapDenied {
                    crate_id,
                    crate_name,
                    op: BlockedOp::Net { kind, host: FixedHost::for_denial_display(host), port },
                    reason,
                })
            }
        }
    }

    /// Checks an environment variable read hostcall for `crate_id`.
    pub fn check_env(&mut self, crate_id: CrateId, var_name: &str) -> Result<CapGrant, CapDenied> {
        let (crate_name, policy) = self.table.lookup(crate_id);
        match policy.evaluate_env(var_name) {
            Ok(()) => {
                self.grants_issued = self.grants_issued.saturating_add(1);
                Ok(CapGrant::mint(crate_id, CapGrantKind::Env, self.grants_issued))
            }
            Err(cause) => {
                self.denials_recorded = self.denials_recorded.saturating_add(1);
                let reason = match cause {
                    EnvDenyCause::ExplicitDeny => DenyReason::ExplicitDenyRule,
                    EnvDenyCause::SecretLookingEnv => DenyReason::SecretEnvVarDenied,
                    EnvDenyCause::NotAllowed => {
                        if policy.is_pure_dependency() {
                            DenyReason::PureDependencyIsolated
                        } else {
                            DenyReason::NotAllowed
                        }
                    }
                };
                Err(CapDenied {
                    crate_id,
                    crate_name,
                    op: BlockedOp::Env { var: FixedName::for_denial_display(var_name) },
                    reason,
                })
            }
        }
    }

    /// Checks a subprocess spawn hostcall for `crate_id`.
    pub fn check_proc(&mut self, crate_id: CrateId, exe_name: &str) -> Result<CapGrant, CapDenied> {
        let (crate_name, policy) = self.table.lookup(crate_id);
        match policy.evaluate_proc(exe_name) {
            Ok(()) => {
                self.grants_issued = self.grants_issued.saturating_add(1);
                Ok(CapGrant::mint(crate_id, CapGrantKind::Proc, self.grants_issued))
            }
            Err(cause) => {
                self.denials_recorded = self.denials_recorded.saturating_add(1);
                let reason = match cause {
                    ProcDenyCause::ExplicitDeny => DenyReason::ExplicitDenyRule,
                    ProcDenyCause::NotAllowed => {
                        if policy.is_pure_dependency() {
                            DenyReason::PureDependencyIsolated
                        } else {
                            DenyReason::NotAllowed
                        }
                    }
                };
                Err(CapDenied {
                    crate_id,
                    crate_name,
                    op: BlockedOp::Proc { exe: FixedName::for_denial_display(exe_name) },
                    reason,
                })
            }
        }
    }

    /// Frees the broker and its capability table in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.table.free(alloc);
    }
}

impl<'id, 'a, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CapabilityBroker<'id> {
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

#[cfg(test)]
#[test]
fn narrowing_root_restricts_existing_and_default_grants() {
    use crate::tests::{ok, run_leak_checked};

    run_leak_checked(|alloc| {
        let mut root = CapabilityPolicy::allow_all();
        root.limits.max_fuel = 10;
        let table = match CrateCapabilityTable::new(CrateId::ROOT, "main", root) {
            Ok(t) => t,
            Err((p, _)) => {
                p.free(alloc);
                panic!("failed to build table");
            }
        };
        let mut table = LinearGuard::new(table, |t: CrateCapabilityTable<'_>| t.free(alloc));
        let dep = CrateId(1);
        assert!(table.lookup(dep).1.limits.max_fuel == 10);
        let request = LinearGuard::new(
            ok(CapabilityPolicy::workspace_dev_default("/work", alloc)),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        ok(table.grant_crate_attenuated(dep, "dep", &request, alloc));
        assert!(table.lookup(dep).1.evaluate_env("TERM").is_ok());
        let mut narrow = LinearGuard::new(
            CapabilityPolicy::remote_run_default(),
            |p: CapabilityPolicy<'_>| p.free(alloc),
        );
        narrow.limits.max_fuel = 1;
        narrow.allow_stdio = false;
        ok(table.grant_crate_attenuated(CrateId::ROOT, "main", &narrow, alloc));
        assert!(table.lookup(dep).1.evaluate_env("TERM").is_err());
        assert!(!table.lookup(dep).1.allow_stdio);
        assert!(table.lookup(dep).1.limits.max_fuel == 1);
        assert!(table.lookup(CrateId(2)).1.limits.max_fuel == 1);
    });
}
