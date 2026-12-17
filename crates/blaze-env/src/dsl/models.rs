//! Repository, home, and system builders, validation, and canonical ordering.

#![blaze::sans_io]

use blaze_own::{Alloc, Arena};

use super::EnvVar;
use crate::ArenaGuard;
use crate::types::{CapProfile, Digest32, EnvError, FileMode, HostPlatform, PkgSource, ShellKind};

impl<'a> ArenaGuard<'a, EnvVar<'a>> {
    pub(crate) fn upsert(&mut self, var: EnvVar<'a>) -> Result<(), EnvError> using alloc: Alloc<'a> {
        var.validate()?;
        for existing in self.as_mut_slice() {
            if existing.key == var.key {
                existing.value = var.value;
                return Ok(());
            }
        }
        self.append(var)
    }
}

/// Declared package dependency in `RepoEnv`, `HomeSpec`, or `SystemSpec`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PkgSpec<'a> {
    pub name: &'a str,
    pub source: PkgSource,
    pub version_req: &'a str,
    pub bin: &'a str,
    pub target: HostPlatform,
    pub cap_profile: CapProfile,
}

impl<'a> ArenaGuard<'a, PkgSpec<'a>> {
    pub(super) fn append_package(&mut self, pkg: PkgSpec<'a>) -> Result<(), EnvError> using alloc: Alloc<'a> {
        if !pkg.bin.is_empty() && !crate::lock::is_safe_relative_path(pkg.bin) {
            return Err(EnvError::MalformedWireLine { line: 0, what: "invalid package binary path" });
        }
        self.append(pkg)
    }

    fn sort_packages(&mut self) {
        self.as_mut_slice().sort_unstable_by(|a, b| {
            (a.name, a.target, a.version_req, a.source, a.bin, a.cap_profile)
                .cmp(&(b.name, b.target, b.version_req, b.source, b.bin, b.cap_profile))
        });
    }
}

impl<'a> PkgSpec<'a> {
    /// Convenience constructor for an attested `BZBT01` binary release (`Pkg::attested`).
    #[inline]
    pub const fn attested(name: &'a str, version_req: &'a str, target: HostPlatform) -> PkgSpec<'a> {
        PkgSpec {
            name,
            source: PkgSource::Attested,
            version_req,
            bin: "",
            target,
            cap_profile: CapProfile::Workspace,
        }
    }

    /// Convenience constructor for a pinned release package.
    #[inline]
    pub const fn release(name: &'a str, version_req: &'a str, target: HostPlatform) -> PkgSpec<'a> {
        PkgSpec {
            name,
            source: PkgSource::Release,
            version_req,
            bin: "",
            target,
            cap_profile: CapProfile::Workspace,
        }
    }

    /// Convenience constructor for a registry package.
    #[inline]
    pub const fn registry(name: &'a str, version_req: &'a str, target: HostPlatform) -> PkgSpec<'a> {
        PkgSpec {
            name,
            source: PkgSource::Registry,
            version_req,
            bin: "",
            target,
            cap_profile: CapProfile::ReadOnly,
        }
    }

    /// Sets the binary entrypoint name.
    #[inline]
    pub const fn with_bin(mut self, bin: &'a str) -> PkgSpec<'a> {
        self.bin = bin;
        self
    }

    /// Sets the `.blzcap` least-privilege capability profile.
    #[inline]
    pub const fn with_cap(mut self, cap_profile: CapProfile) -> PkgSpec<'a> {
        self.cap_profile = cap_profile;
        self
    }
}

/// Pure deterministic build action (Buck2-style rule action, statically typed in Blaze).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct RuleAction<'a> {
    pub program: &'a str,
    pub args: &'a [&'a str],
    pub deterministic: bool,
}

/// Declarative pure build rule (`BuildRule` in `blaze.rs`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct BuildRule<'a> {
    pub name: &'a str,
    pub inputs: &'a [&'a str],
    pub outputs: &'a [&'a str],
    pub action: RuleAction<'a>,
}

/// Layer 1: Per-repository deterministic environment (`<repo>/blaze.rs`).
///
/// Works standalone in any Git repo on macOS, Linux, or `blazeOS`.
pub struct RepoEnv<'a> {
    pub blaze_version: &'a str,
    pub packages: ArenaGuard<'a, PkgSpec<'a>>,
    pub vars: ArenaGuard<'a, EnvVar<'a>>,
    pub rules: ArenaGuard<'a, BuildRule<'a>>,
}

impl<'a> RepoEnv<'a> {
    /// Empty repo environment (allocates nothing).
    #[inline]
    pub const fn new() -> RepoEnv<'a> {
        RepoEnv {
            blaze_version: "",
            packages: ArenaGuard::new(),
            vars: ArenaGuard::new(),
            rules: ArenaGuard::new(),
        }
    }

    /// Pins the exact Blaze version for this repository.
    #[inline]
    pub const fn with_blaze(mut self, version: &'a str) -> RepoEnv<'a> {
        self.blaze_version = version;
        self
    }

    /// Appends a package specification.
    pub fn with_pkg(mut self, arena: Arena<'a>, pkg: PkgSpec<'a>) -> Result<RepoEnv<'a>, EnvError> {
        with alloc = arena.alloc() { self.packages.append_package(pkg) }?;
        Ok(self)
    }

    /// Appends or replaces an explicit deterministic environment variable.
    pub fn with_var(
        mut self,
        arena: Arena<'a>,
        key: &'a str,
        value: &'a str,
    ) -> Result<RepoEnv<'a>, EnvError> {
        with alloc = arena.alloc() { self.vars.upsert(EnvVar { key, value }) }?;
        Ok(self)
    }

    /// Appends a pure deterministic build rule.
    pub fn with_rule(
        mut self,
        arena: Arena<'a>,
        rule: BuildRule<'a>,
    ) -> Result<RepoEnv<'a>, EnvError> {
        with alloc = arena.alloc() { self.rules.append(rule) }?;
        Ok(self)
    }

    /// Sorts packages, vars, and rules into canonical order (Rule 25).
    pub fn canonicalize(&mut self) {
        self.packages.sort_packages();
        self.vars.as_mut_slice().sort_unstable_by(|a, b| a.key.cmp(b.key));
        self.rules.as_mut_slice().sort_unstable();
    }
}

impl Default for RepoEnv<'_> {
    #[inline]
    fn default() -> Self {
        RepoEnv::new()
    }
}

/// Declarative dotfile entry in [`HomeSpec`] (content-addressed, never drifted).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DotfileSpec<'a> {
    pub rel_path: &'a str,
    pub content_blake3: Digest32,
    pub mode: FileMode,
}

/// Declarative user or system service unit (`launchd`, `systemd`, or `blazeOS` service table).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ServiceSpec<'a> {
    pub name: &'a str,
    pub exec_path: &'a str,
    pub args_hash: Digest32,
    pub cap_profile: CapProfile,
    pub auto_start: bool,
}

impl ServiceSpec<'_> {
    fn validate(&self) -> Result<(), EnvError> {
        if self.name.contains('/') || !crate::lock::is_safe_relative_path(self.name) {
            return Err(EnvError::MalformedWireLine { line: 0, what: "invalid service name" });
        }
        let path = self.exec_path.strip_prefix('/').unwrap_or(self.exec_path);
        if !crate::lock::is_safe_relative_path(path) {
            return Err(EnvError::MalformedWireLine { line: 0, what: "invalid service executable path" });
        }
        Ok(())
    }
}

/// Layer 2: User home environment specification (`~/.blaze/home.rs`, replaces Home Manager).
///
/// Works **standalone** on macOS or any Linux distro (`blaze home switch`) AND can be embedded
/// directly inside [`SystemSpec`] (`blaze os switch`).
pub struct HomeSpec<'a> {
    pub blaze_version: &'a str,
    pub packages: ArenaGuard<'a, PkgSpec<'a>>,
    pub dotfiles: ArenaGuard<'a, DotfileSpec<'a>>,
    pub vars: ArenaGuard<'a, EnvVar<'a>>,
    pub shells: ArenaGuard<'a, ShellKind>,
    pub services: ArenaGuard<'a, ServiceSpec<'a>>,
}

impl<'a> HomeSpec<'a> {
    /// Empty home specification (allocates nothing).
    #[inline]
    pub const fn new() -> HomeSpec<'a> {
        HomeSpec {
            blaze_version: "",
            packages: ArenaGuard::new(),
            dotfiles: ArenaGuard::new(),
            vars: ArenaGuard::new(),
            shells: ArenaGuard::new(),
            services: ArenaGuard::new(),
        }
    }

    /// Pins the global user Blaze version.
    #[inline]
    pub const fn with_blaze(mut self, version: &'a str) -> HomeSpec<'a> {
        self.blaze_version = version;
        self
    }

    /// Adds a user package (attested `BZBT01` + `.blzcap` profile).
    pub fn with_pkg(mut self, arena: Arena<'a>, pkg: PkgSpec<'a>) -> Result<HomeSpec<'a>, EnvError> {
        with alloc = arena.alloc() { self.packages.append_package(pkg) }?;
        Ok(self)
    }

    /// Adds or replaces a declarative dotfile.
    pub fn with_dotfile(
        mut self,
        arena: Arena<'a>,
        dot: DotfileSpec<'a>,
    ) -> Result<HomeSpec<'a>, EnvError> {
        if !crate::lock::is_safe_relative_path(dot.rel_path) {
            return Err(EnvError::MalformedWireLine { line: 0, what: "invalid home-relative dotfile path" });
        }
        for existing in self.dotfiles.as_mut_slice() {
            if existing.rel_path == dot.rel_path {
                *existing = dot;
                return Ok(self);
            }
        }
        with alloc = arena.alloc() { self.dotfiles.append(dot) }?;
        Ok(self)
    }

    /// Adds or replaces a user environment variable.
    pub fn with_var(
        mut self,
        arena: Arena<'a>,
        key: &'a str,
        value: &'a str,
    ) -> Result<HomeSpec<'a>, EnvError> {
        with alloc = arena.alloc() { self.vars.upsert(EnvVar { key, value }) }?;
        Ok(self)
    }

    /// Enables built-in `direnv` shell hook integration for `shell`.
    pub fn with_shell(mut self, arena: Arena<'a>, shell: ShellKind) -> Result<HomeSpec<'a>, EnvError> {
        if !self.shells.as_slice().contains(&shell) {
            with alloc = arena.alloc() { self.shells.append(shell) }?;
        }
        Ok(self)
    }

    /// Adds or replaces a user service unit.
    pub fn with_service(
        mut self,
        arena: Arena<'a>,
        service: ServiceSpec<'a>,
    ) -> Result<HomeSpec<'a>, EnvError> {
        service.validate()?;
        for existing in self.services.as_mut_slice() {
            if existing.name == service.name {
                *existing = service;
                return Ok(self);
            }
        }
        with alloc = arena.alloc() { self.services.append(service) }?;
        Ok(self)
    }

    /// Sorts all collections into canonical order.
    pub fn canonicalize(&mut self) {
        self.packages.sort_packages();
        self.dotfiles.as_mut_slice().sort_unstable_by(|a, b| a.rel_path.cmp(b.rel_path));
        self.vars.as_mut_slice().sort_unstable_by(|a, b| a.key.cmp(b.key));
        self.shells.as_mut_slice().sort_unstable();
        self.services.as_mut_slice().sort_unstable_by(|a, b| a.name.cmp(b.name));
    }
}

impl Default for HomeSpec<'_> {
    #[inline]
    fn default() -> Self {
        HomeSpec::new()
    }
}

/// Declarative macOS `defaults` entry (`HostPlatform::DarwinAarch64`, replaces `nix-darwin`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DarwinDefaultSpec<'a> {
    pub domain: &'a str,
    pub key: &'a str,
    pub value: &'a str,
}

/// Declarative Linux kernel `sysctl` parameter (`HostPlatform::LinuxAarch64`, e.g. `io_uring`, UDP, `mlx5`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SysctlSpec<'a> {
    pub key: &'a str,
    pub value: &'a str,
}

/// Declarative host firewall port rule (including `IXTP01` transport).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FirewallPortSpec {
    pub port: u16,
    pub proto_udp: bool,
    pub allow_ixtp: bool,
}

/// Bare-metal `blazeOS` AArch64 boot image hardware & root capability specification.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BareMetalSpec<'a> {
    pub nic_driver: &'a str,
    pub nvme_cas_mount: &'a str,
    pub cap_root_policy: CapProfile,
}

impl BareMetalSpec<'_> {
    pub(crate) fn validate(&self) -> Result<(), EnvError> {
        use crate::lock::is_safe_relative_path;

        // A device-qualified mount (nvme0n1:/cas) has two independent paths.
        let mount = match self.nvme_cas_mount.split_once(':') {
            Some((device, mount)) => {
                if !is_safe_relative_path(device.strip_prefix('/').unwrap_or(device)) {
                    return Err(EnvError::MalformedWireLine { line: 0, what: "invalid CAS device" });
                }
                mount
            }
            None => self.nvme_cas_mount,
        };
        if !mount.strip_prefix('/').is_some_and(is_safe_relative_path) {
            return Err(EnvError::MalformedWireLine { line: 0, what: "invalid absolute CAS mount" });
        }
        Ok(())
    }
}

/// Layer 3: Full declarative host/OS specification (`system.rs`).
///
/// Unifies `nix-darwin` (`DarwinAarch64`), `NixOS` (`LinuxAarch64`), and bare-metal `blazeOS`
/// (`BlazeOsBareMetalAarch64`), optionally embedding a [`HomeSpec`] in one atomic generation graph.
pub struct SystemSpec<'a> {
    pub platform: HostPlatform,
    pub hostname: &'a str,
    pub blaze_version: &'a str,
    pub packages: ArenaGuard<'a, PkgSpec<'a>>,
    pub services: ArenaGuard<'a, ServiceSpec<'a>>,
    pub darwin_defaults: ArenaGuard<'a, DarwinDefaultSpec<'a>>,
    pub linux_sysctls: ArenaGuard<'a, SysctlSpec<'a>>,
    pub firewall_ports: ArenaGuard<'a, FirewallPortSpec>,
    pub bare_metal: Option<BareMetalSpec<'a>>,
    pub embedded_home: Option<HomeSpec<'a>>,
}

impl<'a> SystemSpec<'a> {
    /// Empty system specification for `platform`.
    #[inline]
    pub const fn new(platform: HostPlatform) -> SystemSpec<'a> {
        SystemSpec {
            platform,
            hostname: "blaze-host",
            blaze_version: "",
            packages: ArenaGuard::new(),
            services: ArenaGuard::new(),
            darwin_defaults: ArenaGuard::new(),
            linux_sysctls: ArenaGuard::new(),
            firewall_ports: ArenaGuard::new(),
            bare_metal: None,
            embedded_home: None,
        }
    }

    /// Sets the host name.
    #[inline]
    pub const fn with_hostname(mut self, hostname: &'a str) -> SystemSpec<'a> {
        self.hostname = hostname;
        self
    }

    /// Pins the system Blaze version.
    #[inline]
    pub const fn with_blaze(mut self, version: &'a str) -> SystemSpec<'a> {
        self.blaze_version = version;
        self
    }

    /// Adds a system-wide attested package.
    pub fn with_pkg(mut self, arena: Arena<'a>, pkg: PkgSpec<'a>) -> Result<SystemSpec<'a>, EnvError> {
        with alloc = arena.alloc() { self.packages.append_package(pkg) }?;
        Ok(self)
    }

    /// Adds or replaces a system daemon / `launchd` / `systemd` / `blazeOS` service unit.
    pub fn with_service(
        mut self,
        arena: Arena<'a>,
        service: ServiceSpec<'a>,
    ) -> Result<SystemSpec<'a>, EnvError> {
        service.validate()?;
        for existing in self.services.as_mut_slice() {
            if existing.name == service.name {
                *existing = service;
                return Ok(self);
            }
        }
        with alloc = arena.alloc() { self.services.append(service) }?;
        Ok(self)
    }

    /// Adds or replaces a macOS `defaults` setting (`DarwinAarch64`).
    pub fn with_darwin_default(
        mut self,
        arena: Arena<'a>,
        entry: DarwinDefaultSpec<'a>,
    ) -> Result<SystemSpec<'a>, EnvError> {
        for existing in self.darwin_defaults.as_mut_slice() {
            if existing.domain == entry.domain && existing.key == entry.key {
                existing.value = entry.value;
                return Ok(self);
            }
        }
        with alloc = arena.alloc() { self.darwin_defaults.append(entry) }?;
        Ok(self)
    }

    /// Adds or replaces a Linux `sysctl` parameter (`LinuxAarch64`).
    pub fn with_sysctl(
        mut self,
        arena: Arena<'a>,
        entry: SysctlSpec<'a>,
    ) -> Result<SystemSpec<'a>, EnvError> {
        for existing in self.linux_sysctls.as_mut_slice() {
            if existing.key == entry.key {
                existing.value = entry.value;
                return Ok(self);
            }
        }
        with alloc = arena.alloc() { self.linux_sysctls.append(entry) }?;
        Ok(self)
    }

    /// Adds a declarative firewall / `IXTP01` port allowance.
    pub fn with_firewall_port(
        mut self,
        arena: Arena<'a>,
        entry: FirewallPortSpec,
    ) -> Result<SystemSpec<'a>, EnvError> {
        if !self.firewall_ports.as_slice().contains(&entry) {
            with alloc = arena.alloc() { self.firewall_ports.append(entry) }?;
        }
        Ok(self)
    }

    /// Attaches bare-metal `blazeOS` hardware & root policy configuration.
    #[inline]
    pub const fn with_bare_metal(mut self, spec: BareMetalSpec<'a>) -> SystemSpec<'a> {
        self.bare_metal = Some(spec);
        self
    }

    /// Embeds a composable [`HomeSpec`] inside this system generation.
    #[inline]
    pub fn with_home(mut self, home: HomeSpec<'a>) -> SystemSpec<'a> {
        self.embedded_home = Some(home);
        self
    }

    /// Canonicalizes all sorted tables across system and embedded home layers.
    pub fn canonicalize(&mut self) {
        self.packages.sort_packages();
        self.services.as_mut_slice().sort_unstable_by(|a, b| a.name.cmp(b.name));
        self.darwin_defaults
            .as_mut_slice()
            .sort_unstable_by(|a, b| (a.domain, a.key).cmp(&(b.domain, b.key)));
        self.linux_sysctls.as_mut_slice().sort_unstable_by(|a, b| a.key.cmp(b.key));
        self.firewall_ports.as_mut_slice().sort_unstable();
        if let Some(home) = &mut self.embedded_home {
            home.canonicalize();
        }
    }
}
