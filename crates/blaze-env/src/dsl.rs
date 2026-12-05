//! Unified 3-layer pure deterministic Blaze configuration DSL (`RepoEnv` ⊂ `HomeSpec` ⊂ `SystemSpec`)
//! and bounded sans-IO `#[blaze::pure]` source evaluator (`PureBlazeEval`).
//!
//! Users write pure, statically typed Blaze Rust instead of TOML/Starlark/Nix:
//! ```text
//! #[blaze::pure]
//! pub fn env(host: Target) -> Env {
//!     Env::new()
//!         .blaze("0.20261203.0")
//!         .pkg(Pkg::attested("indexable-inc/blaze", "0.20261203.0"))
//!         .var("EDITOR", "zed")
//! }
//! ```
//!
//! Every layer is independently usable AND composable:
//! - [`RepoEnv`] (`<repo>/blaze.rs`): standalone per-repo env, packages, and pure build rules.
//! - [`HomeSpec`] (`~/.blaze/home.rs`): standalone Home Manager replacement on macOS/Linux, OR
//!   embedded inside [`SystemSpec`].
//! - [`SystemSpec`] (`system.rs`): unified host spec for `DarwinAarch64` (`nix-darwin`),
//!   `LinuxAarch64` (`NixOS`), and `BlazeOsBareMetalAarch64` (bare-metal `blazeOS`).

#![blaze::sans_io]

use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
use blaze_own::{Arena, FrameString, FrameVec};

use crate::types::{
    CapProfile, Digest32, EnvError, EvalCacheKey, FileMode, HostPlatform, ManifestDigest,
    PkgSource, ShellKind, SystemDigest, Target,
};

/// Maximum tokens accepted by [`PureBlazeEval`] in a single config file (Rule 18).
pub const MAX_EVAL_TOKENS: usize = 32_768;
/// Maximum `const` / `let` bindings in a single pure config evaluation (Rule 18).
pub const MAX_EVAL_BINDINGS: usize = 256;
/// Default deterministic step budget for [`PureBlazeEval`] (Rule 18).
pub const DEFAULT_EVAL_STEPS: u32 = 16_384;

/// Deterministic step and resource bounds for evaluating a `#[blaze::pure]` config file.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PureEvalBudget {
    pub max_steps: u32,
    pub max_tokens: usize,
    pub max_bindings: usize,
}

impl PureEvalBudget {
    /// Production default bounds.
    pub const SHIPPED: PureEvalBudget = PureEvalBudget {
        max_steps: DEFAULT_EVAL_STEPS,
        max_tokens: MAX_EVAL_TOKENS,
        max_bindings: MAX_EVAL_BINDINGS,
    };
}

/// Content-addressed read-only tree handle passed into pure build/config evaluation.
/// Replaces ambient filesystem reads so `EffectSet::EMPTY` stays sound.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ReadOnlyTree<'a> {
    pub root: &'a str,
    pub content_digest: Digest32,
}

/// Deterministic environment variable assignment (explicit only; zero ambient inheritance).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct EnvVar<'a> {
    pub key: &'a str,
    pub value: &'a str,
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
#[derive(PartialEq, Eq, Debug)]
pub struct RuleAction<'a> {
    pub program: &'a str,
    pub args: FrameVec<'a, &'a str>,
    pub deterministic: bool,
}

/// Declarative pure build rule (`BuildRule` in `blaze.rs`).
#[derive(PartialEq, Eq, Debug)]
pub struct BuildRule<'a> {
    pub name: &'a str,
    pub inputs: FrameVec<'a, &'a str>,
    pub outputs: FrameVec<'a, &'a str>,
    pub action: RuleAction<'a>,
}

/// Layer 1: Per-repository deterministic environment (`<repo>/blaze.rs`).
///
/// Works standalone in any Git repo on macOS, Linux, or `blazeOS`.
pub struct RepoEnv<'a> {
    pub blaze_version: &'a str,
    pub packages: FrameVec<'a, PkgSpec<'a>>,
    pub vars: FrameVec<'a, EnvVar<'a>>,
    pub rules: FrameVec<'a, BuildRule<'a>>,
}

impl<'a> RepoEnv<'a> {
    /// Empty repo environment (allocates nothing).
    #[inline]
    pub const fn new() -> RepoEnv<'a> {
        RepoEnv {
            blaze_version: "",
            packages: FrameVec::new(),
            vars: FrameVec::new(),
            rules: FrameVec::new(),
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
        self.packages.try_push(&arena, pkg).map_err(|_| EnvError::AllocFailed)?;
        Ok(self)
    }

    /// Appends or replaces an explicit deterministic environment variable.
    pub fn with_var(
        mut self,
        arena: Arena<'a>,
        key: &'a str,
        value: &'a str,
    ) -> Result<RepoEnv<'a>, EnvError> {
        for existing in self.vars.as_mut_slice() {
            if existing.key == key {
                existing.value = value;
                return Ok(self);
            }
        }
        self.vars
            .try_push(&arena, EnvVar { key, value })
            .map_err(|_| EnvError::AllocFailed)?;
        Ok(self)
    }

    /// Appends a pure deterministic build rule.
    pub fn with_rule(
        mut self,
        arena: Arena<'a>,
        rule: BuildRule<'a>,
    ) -> Result<RepoEnv<'a>, EnvError> {
        self.rules.try_push(&arena, rule).map_err(|_| EnvError::AllocFailed)?;
        Ok(self)
    }

    /// Sorts packages, vars, and rules into canonical order (Rule 25).
    pub fn canonicalize(&mut self) {
        self.packages
            .as_mut_slice()
            .sort_unstable_by(|a, b| (a.name, a.target, a.version_req).cmp(&(b.name, b.target, b.version_req)));
        self.vars.as_mut_slice().sort_unstable_by(|a, b| a.key.cmp(b.key));
        self.rules.as_mut_slice().sort_unstable_by(|a, b| a.name.cmp(b.name));
    }

    /// Computes the canonical domain-separated BLAKE3 digest of this `RepoEnv`.
    pub fn manifest_digest(&self) -> ManifestDigest {
        let mut h = blaze_blake3::Hasher::new_derive_key("blaze-env repo-manifest v1");
        hash_str(&mut h, self.blaze_version);
        hash_usize(&mut h, self.packages.len());
        for pkg in self.packages.as_slice() {
            hash_pkg(&mut h, pkg);
        }
        hash_usize(&mut h, self.vars.len());
        for var in self.vars.as_slice() {
            hash_str(&mut h, var.key);
            hash_str(&mut h, var.value);
        }
        hash_usize(&mut h, self.rules.len());
        for rule in self.rules.as_slice() {
            hash_str(&mut h, rule.name);
            hash_usize(&mut h, rule.inputs.len());
            for inp in rule.inputs.as_slice() {
                hash_str(&mut h, inp);
            }
            hash_usize(&mut h, rule.outputs.len());
            for outp in rule.outputs.as_slice() {
                hash_str(&mut h, outp);
            }
            hash_str(&mut h, rule.action.program);
            hash_usize(&mut h, rule.action.args.len());
            for arg in rule.action.args.as_slice() {
                hash_str(&mut h, arg);
            }
            h.update(&[u8::from(rule.action.deterministic)]);
        }
        ManifestDigest::from_bytes(h.finalize())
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

/// Layer 2: User home environment specification (`~/.blaze/home.rs`, replaces Home Manager).
///
/// Works **standalone** on macOS or any Linux distro (`blaze home switch`) AND can be embedded
/// directly inside [`SystemSpec`] (`blaze os switch`).
pub struct HomeSpec<'a> {
    pub blaze_version: &'a str,
    pub packages: FrameVec<'a, PkgSpec<'a>>,
    pub dotfiles: FrameVec<'a, DotfileSpec<'a>>,
    pub vars: FrameVec<'a, EnvVar<'a>>,
    pub shells: FrameVec<'a, ShellKind>,
    pub services: FrameVec<'a, ServiceSpec<'a>>,
}

impl<'a> HomeSpec<'a> {
    /// Empty home specification (allocates nothing).
    #[inline]
    pub const fn new() -> HomeSpec<'a> {
        HomeSpec {
            blaze_version: "",
            packages: FrameVec::new(),
            dotfiles: FrameVec::new(),
            vars: FrameVec::new(),
            shells: FrameVec::new(),
            services: FrameVec::new(),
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
        self.packages.try_push(&arena, pkg).map_err(|_| EnvError::AllocFailed)?;
        Ok(self)
    }

    /// Adds or replaces a declarative dotfile.
    pub fn with_dotfile(
        mut self,
        arena: Arena<'a>,
        dot: DotfileSpec<'a>,
    ) -> Result<HomeSpec<'a>, EnvError> {
        for existing in self.dotfiles.as_mut_slice() {
            if existing.rel_path == dot.rel_path {
                *existing = dot;
                return Ok(self);
            }
        }
        self.dotfiles.try_push(&arena, dot).map_err(|_| EnvError::AllocFailed)?;
        Ok(self)
    }

    /// Adds or replaces a user environment variable.
    pub fn with_var(
        mut self,
        arena: Arena<'a>,
        key: &'a str,
        value: &'a str,
    ) -> Result<HomeSpec<'a>, EnvError> {
        for existing in self.vars.as_mut_slice() {
            if existing.key == key {
                existing.value = value;
                return Ok(self);
            }
        }
        self.vars
            .try_push(&arena, EnvVar { key, value })
            .map_err(|_| EnvError::AllocFailed)?;
        Ok(self)
    }

    /// Enables built-in `direnv` shell hook integration for `shell`.
    pub fn with_shell(mut self, arena: Arena<'a>, shell: ShellKind) -> Result<HomeSpec<'a>, EnvError> {
        if !self.shells.as_slice().contains(&shell) {
            self.shells.try_push(&arena, shell).map_err(|_| EnvError::AllocFailed)?;
        }
        Ok(self)
    }

    /// Adds or replaces a user service unit.
    pub fn with_service(
        mut self,
        arena: Arena<'a>,
        service: ServiceSpec<'a>,
    ) -> Result<HomeSpec<'a>, EnvError> {
        for existing in self.services.as_mut_slice() {
            if existing.name == service.name {
                *existing = service;
                return Ok(self);
            }
        }
        self.services.try_push(&arena, service).map_err(|_| EnvError::AllocFailed)?;
        Ok(self)
    }

    /// Sorts all collections into canonical order.
    pub fn canonicalize(&mut self) {
        self.packages
            .as_mut_slice()
            .sort_unstable_by(|a, b| (a.name, a.target, a.version_req).cmp(&(b.name, b.target, b.version_req)));
        self.dotfiles.as_mut_slice().sort_unstable_by(|a, b| a.rel_path.cmp(b.rel_path));
        self.vars.as_mut_slice().sort_unstable_by(|a, b| a.key.cmp(b.key));
        self.shells.as_mut_slice().sort_unstable();
        self.shells.dedup();
        self.services.as_mut_slice().sort_unstable_by(|a, b| a.name.cmp(b.name));
    }

    /// Canonical BLAKE3 digest of all declarative dotfiles.
    pub fn dotfiles_hash(&self) -> Digest32 {
        let mut h = blaze_blake3::Hasher::new_derive_key("blaze-env dotfiles v1");
        hash_usize(&mut h, self.dotfiles.len());
        for dot in self.dotfiles.as_slice() {
            hash_str(&mut h, dot.rel_path);
            h.update(dot.content_blake3.as_bytes());
            h.update(&dot.mode.bits().to_le_bytes());
        }
        Digest32::from_bytes(h.finalize())
    }

    /// Canonical BLAKE3 digest of all user services.
    pub fn services_hash(&self) -> Digest32 {
        let mut h = blaze_blake3::Hasher::new_derive_key("blaze-env home-services v1");
        hash_usize(&mut h, self.services.len());
        for svc in self.services.as_slice() {
            hash_service(&mut h, svc);
        }
        Digest32::from_bytes(h.finalize())
    }

    /// Canonical BLAKE3 digest of this entire `HomeSpec`.
    pub fn manifest_digest(&self) -> ManifestDigest {
        let mut h = blaze_blake3::Hasher::new_derive_key("blaze-env home-manifest v1");
        hash_home(&mut h, self);
        ManifestDigest::from_bytes(h.finalize())
    }

    /// Content-addressed generation digest for standalone `blaze home switch`.
    pub fn system_digest(&self) -> SystemDigest {
        SystemDigest(self.manifest_digest().0)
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

/// Layer 3: Full declarative host/OS specification (`system.rs`).
///
/// Unifies `nix-darwin` (`DarwinAarch64`), `NixOS` (`LinuxAarch64`), and bare-metal `blazeOS`
/// (`BlazeOsBareMetalAarch64`), optionally embedding a [`HomeSpec`] in one atomic generation graph.
pub struct SystemSpec<'a> {
    pub platform: HostPlatform,
    pub hostname: &'a str,
    pub blaze_version: &'a str,
    pub packages: FrameVec<'a, PkgSpec<'a>>,
    pub services: FrameVec<'a, ServiceSpec<'a>>,
    pub darwin_defaults: FrameVec<'a, DarwinDefaultSpec<'a>>,
    pub linux_sysctls: FrameVec<'a, SysctlSpec<'a>>,
    pub firewall_ports: FrameVec<'a, FirewallPortSpec>,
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
            packages: FrameVec::new(),
            services: FrameVec::new(),
            darwin_defaults: FrameVec::new(),
            linux_sysctls: FrameVec::new(),
            firewall_ports: FrameVec::new(),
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
        self.packages.try_push(&arena, pkg).map_err(|_| EnvError::AllocFailed)?;
        Ok(self)
    }

    /// Adds or replaces a system daemon / `launchd` / `systemd` / `blazeOS` service unit.
    pub fn with_service(
        mut self,
        arena: Arena<'a>,
        service: ServiceSpec<'a>,
    ) -> Result<SystemSpec<'a>, EnvError> {
        for existing in self.services.as_mut_slice() {
            if existing.name == service.name {
                *existing = service;
                return Ok(self);
            }
        }
        self.services.try_push(&arena, service).map_err(|_| EnvError::AllocFailed)?;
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
        self.darwin_defaults
            .try_push(&arena, entry)
            .map_err(|_| EnvError::AllocFailed)?;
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
        self.linux_sysctls
            .try_push(&arena, entry)
            .map_err(|_| EnvError::AllocFailed)?;
        Ok(self)
    }

    /// Adds a declarative firewall / `IXTP01` port allowance.
    pub fn with_firewall_port(
        mut self,
        arena: Arena<'a>,
        entry: FirewallPortSpec,
    ) -> Result<SystemSpec<'a>, EnvError> {
        if !self.firewall_ports.as_slice().contains(&entry) {
            self.firewall_ports
                .try_push(&arena, entry)
                .map_err(|_| EnvError::AllocFailed)?;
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
        self.packages
            .as_mut_slice()
            .sort_unstable_by(|a, b| (a.name, a.target, a.version_req).cmp(&(b.name, b.target, b.version_req)));
        self.services.as_mut_slice().sort_unstable_by(|a, b| a.name.cmp(b.name));
        self.darwin_defaults
            .as_mut_slice()
            .sort_unstable_by(|a, b| (a.domain, a.key).cmp(&(b.domain, b.key)));
        self.linux_sysctls.as_mut_slice().sort_unstable_by(|a, b| a.key.cmp(b.key));
        self.firewall_ports.as_mut_slice().sort_unstable();
        self.firewall_ports.dedup();
        if let Some(home) = &mut self.embedded_home {
            home.canonicalize();
        }
    }

    /// Combined BLAKE3 digest of system services + embedded home services.
    pub fn services_hash(&self) -> Digest32 {
        let mut h = blaze_blake3::Hasher::new_derive_key("blaze-env system-services v1");
        hash_usize(&mut h, self.services.len());
        for svc in self.services.as_slice() {
            hash_service(&mut h, svc);
        }
        if let Some(home) = &self.embedded_home {
            h.update(&[1u8]);
            h.update(home.services_hash().as_bytes());
        } else {
            h.update(&[0u8]);
        }
        Digest32::from_bytes(h.finalize())
    }

    /// BLAKE3 digest of embedded dotfiles (or deterministic empty digest if none).
    pub fn dotfiles_hash(&self) -> Digest32 {
        match &self.embedded_home {
            Some(home) => home.dotfiles_hash(),
            None => Digest32::from_bytes(
                blaze_blake3::Hasher::new_derive_key("blaze-env dotfiles v1").finalize(),
            ),
        }
    }

    /// Canonical BLAKE3 manifest digest of this `SystemSpec`.
    pub fn manifest_digest(&self) -> ManifestDigest {
        let mut h = blaze_blake3::Hasher::new_derive_key("blaze-env system-manifest v1");
        h.update(&[self.platform.to_u8()]);
        hash_str(&mut h, self.hostname);
        hash_str(&mut h, self.blaze_version);
        hash_usize(&mut h, self.packages.len());
        for pkg in self.packages.as_slice() {
            hash_pkg(&mut h, pkg);
        }
        hash_usize(&mut h, self.services.len());
        for svc in self.services.as_slice() {
            hash_service(&mut h, svc);
        }
        hash_usize(&mut h, self.darwin_defaults.len());
        for d in self.darwin_defaults.as_slice() {
            hash_str(&mut h, d.domain);
            hash_str(&mut h, d.key);
            hash_str(&mut h, d.value);
        }
        hash_usize(&mut h, self.linux_sysctls.len());
        for s in self.linux_sysctls.as_slice() {
            hash_str(&mut h, s.key);
            hash_str(&mut h, s.value);
        }
        hash_usize(&mut h, self.firewall_ports.len());
        for fw in self.firewall_ports.as_slice() {
            h.update(&fw.port.to_le_bytes());
            h.update(&[u8::from(fw.proto_udp), u8::from(fw.allow_ixtp)]);
        }
        match self.bare_metal {
            Some(bm) => {
                h.update(&[1u8]);
                hash_str(&mut h, bm.nic_driver);
                hash_str(&mut h, bm.nvme_cas_mount);
                hash_str(&mut h, bm.cap_root_policy.as_str());
            }
            None => {
                h.update(&[0u8]);
            }
        }
        match &self.embedded_home {
            Some(home) => {
                h.update(&[1u8]);
                hash_home(&mut h, home);
            }
            None => {
                h.update(&[0u8]);
            }
        }
        ManifestDigest::from_bytes(h.finalize())
    }

    /// Content-addressed BLAKE3 closure digest of this system generation.
    pub fn system_digest(&self) -> SystemDigest {
        SystemDigest(self.manifest_digest().0)
    }
}

fn hash_usize(h: &mut blaze_blake3::Hasher, n: usize) {
    let n64 = u64::try_from(n).unwrap_or(u64::MAX);
    h.update(&n64.to_le_bytes());
}

fn hash_str(h: &mut blaze_blake3::Hasher, s: &str) {
    hash_usize(h, s.len());
    h.update(s.as_bytes());
}

fn hash_pkg(h: &mut blaze_blake3::Hasher, pkg: &PkgSpec<'_>) {
    hash_str(h, pkg.name);
    h.update(&[pkg.source.to_u8()]);
    hash_str(h, pkg.version_req);
    hash_str(h, pkg.bin);
    h.update(&[pkg.target.to_u8()]);
    hash_str(h, pkg.cap_profile.as_str());
}

fn hash_service(h: &mut blaze_blake3::Hasher, svc: &ServiceSpec<'_>) {
    hash_str(h, svc.name);
    hash_str(h, svc.exec_path);
    h.update(svc.args_hash.as_bytes());
    hash_str(h, svc.cap_profile.as_str());
    h.update(&[u8::from(svc.auto_start)]);
}

fn hash_home(h: &mut blaze_blake3::Hasher, home: &HomeSpec<'_>) {
    hash_str(h, home.blaze_version);
    hash_usize(h, home.packages.len());
    for pkg in home.packages.as_slice() {
        hash_pkg(h, pkg);
    }
    hash_usize(h, home.dotfiles.len());
    for dot in home.dotfiles.as_slice() {
        hash_str(&mut *h, dot.rel_path);
        h.update(dot.content_blake3.as_bytes());
        h.update(&dot.mode.bits().to_le_bytes());
    }
    hash_usize(h, home.vars.len());
    for var in home.vars.as_slice() {
        hash_str(h, var.key);
        hash_str(h, var.value);
    }
    hash_usize(h, home.shells.len());
    for shell in home.shells.as_slice() {
        hash_str(h, shell.as_str());
    }
    hash_usize(h, home.services.len());
    for svc in home.services.as_slice() {
        hash_service(h, svc);
    }
}

/// Computes the deterministic content-addressed evaluation memoization key:
/// `BLAKE3(canonical_source + host_target + read_inputs)` (Rule 21, 0 ms warm eval).
pub fn compute_eval_cache_key(
    canonical_source: &str,
    host: Target,
    read_inputs: &[ReadOnlyTree<'_>],
) -> EvalCacheKey {
    let mut h = blaze_blake3::Hasher::new_derive_key("blaze-env pure-eval-key v1");
    hash_str(&mut h, canonical_source);
    h.update(&[host.platform.to_u8()]);
    hash_str(&mut h, host.arch);
    hash_str(&mut h, host.os);
    hash_usize(&mut h, read_inputs.len());
    for tree in read_inputs {
        hash_str(&mut h, tree.root);
        h.update(tree.content_digest.as_bytes());
    }
    EvalCacheKey::from_bytes(h.finalize())
}

// ===========================================================================
// Pure Deterministic Blaze Config Evaluator (`PureBlazeEval`)
// ===========================================================================

/// Lexed non-trivia token with source byte slice and 1-based line number.
#[derive(Clone, Copy, Debug)]
struct LexTok<'a> {
    kind: TokenKind,
    text: &'a str,
    line: u32,
}

/// Frozen `const` / `let` string binding during pure config evaluation.
#[derive(Clone, Copy, Debug)]
struct StrBinding<'a> {
    name: &'a str,
    value: &'a str,
}

/// Forbidden ambient/impure identifiers inside `#[blaze::pure]` configs (`EffectSet::EMPTY`).
const FORBIDDEN_EFFECT_IDENTS: &[&str] = &[
    "unsafe",
    "extern",
    "std",
    "libc",
    "Command",
    "File",
    "OpenOptions",
    "TcpStream",
    "UdpSocket",
    "SystemTime",
    "Instant",
    "thread_rng",
    "RandomState",
    "env_var",
    "var_os",
];

/// Bounded sans-IO evaluator for pure deterministic Blaze config files
/// (`blaze.rs`, `~/.blaze/home.rs`, `system.rs`).
pub struct PureBlazeEval<'a> {
    host: Target,
    budget: PureEvalBudget,
    steps: u32,
    tokens: FrameVec<'a, LexTok<'a>>,
    pos: usize,
    bindings: FrameVec<'a, StrBinding<'a>>,
}

impl<'a> PureBlazeEval<'a> {
    /// Lexes `source` using `blaze-lex`, audits `EffectSet::EMPTY` (zero ambient IO/unsafe),
    /// and prepares the deterministic evaluator.
    pub fn new(
        source: &'a str,
        host: Target,
        budget: PureEvalBudget,
        arena: Arena<'a>,
    ) -> Result<PureBlazeEval<'a>, EnvError> {
        let mut tokens = FrameVec::new();
        let mut offset: usize = 0;
        let mut line: u32 = 1;

        for tok in tokenize(source, FrontmatterAllowed::No, Cpu::BASELINE) {
            let tok_len = usize::try_from(tok.len).unwrap_or(0);
            let end = offset.saturating_add(tok_len).min(source.len());
            let slice = source.get(offset..end).unwrap_or("");
            let tok_line = line;

            for &b in slice.as_bytes() {
                if b == b'\n' {
                    line = line.saturating_add(1);
                }
            }
            offset = end;

            match tok.kind {
                TokenKind::Whitespace
                | TokenKind::LineComment { .. }
                | TokenKind::BlockComment { .. } => continue,
                TokenKind::Ident => {
                    for &banned in FORBIDDEN_EFFECT_IDENTS {
                        if slice == banned {
                            return Err(EnvError::PureEvalDisallowedEffect {
                                line: tok_line,
                                token: banned,
                            });
                        }
                    }
                }
                _ => {}
            }

            if tokens.len() >= budget.max_tokens {
                return Err(EnvError::BoundsExceeded {
                    what: "pure config token count",
                    limit: budget.max_tokens,
                });
            }
            tokens
                .try_push(&arena, LexTok { kind: tok.kind, text: slice, line: tok_line })
                .map_err(|_| EnvError::AllocFailed)?;
        }

        // Audit forbidden path/macro patterns like `include_str!` or `env!`.
        let slice = tokens.as_slice();
        let mut i = 0;
        while i + 1 < slice.len() {
            if slice[i].kind == TokenKind::Ident && slice[i + 1].kind == TokenKind::Bang {
                match slice[i].text {
                    "env" => {
                        return Err(EnvError::PureEvalDisallowedEffect {
                            line: slice[i].line,
                            token: "env!",
                        });
                    }
                    "option_env" => {
                        return Err(EnvError::PureEvalDisallowedEffect {
                            line: slice[i].line,
                            token: "option_env!",
                        });
                    }
                    "include_str" => {
                        return Err(EnvError::PureEvalDisallowedEffect {
                            line: slice[i].line,
                            token: "include_str!",
                        });
                    }
                    "include_bytes" => {
                        return Err(EnvError::PureEvalDisallowedEffect {
                            line: slice[i].line,
                            token: "include_bytes!",
                        });
                    }
                    _ => {}
                }
            }
            i += 1;
        }

        Ok(PureBlazeEval {
            host,
            budget,
            steps: 0,
            tokens,
            pos: 0,
            bindings: FrameVec::new(),
        })
    }

    #[inline]
    fn tick(&mut self) -> Result<(), EnvError> {
        self.steps = self.steps.saturating_add(1);
        if self.steps > self.budget.max_steps {
            return Err(EnvError::PureEvalStepBudgetExceeded { max_steps: self.budget.max_steps });
        }
        Ok(())
    }

    #[inline]
    fn peek(&self) -> Option<LexTok<'a>> {
        self.tokens.as_slice().get(self.pos).copied()
    }

    #[inline]
    fn peek_at(&self, delta: usize) -> Option<LexTok<'a>> {
        self.tokens.as_slice().get(self.pos.saturating_add(delta)).copied()
    }

    #[inline]
    fn bump(&mut self) -> Option<LexTok<'a>> {
        let tok = self.peek()?;
        self.pos += 1;
        Some(tok)
    }

    #[inline]
    fn current_line(&self) -> u32 {
        match self.peek() {
            Some(tok) => tok.line,
            None => self.tokens.as_slice().last().map_or(1, |t| t.line),
        }
    }

    fn bind_str(&mut self, arena: Arena<'a>, name: &'a str, value: &'a str) -> Result<(), EnvError> {
        for existing in self.bindings.as_mut_slice() {
            if existing.name == name {
                existing.value = value;
                return Ok(());
            }
        }
        if self.bindings.len() >= self.budget.max_bindings {
            return Err(EnvError::BoundsExceeded {
                what: "pure config bindings",
                limit: self.budget.max_bindings,
            });
        }
        self.bindings
            .try_push(&arena, StrBinding { name, value })
            .map_err(|_| EnvError::AllocFailed)
    }

    fn lookup_str(&self, name: &str) -> Option<&'a str> {
        for b in self.bindings.as_slice() {
            if b.name == name {
                return Some(b.value);
            }
        }
        None
    }

    fn skip_attributes(&mut self) -> Result<(), EnvError> {
        while let Some(tok) = self.peek() {
            self.tick()?;
            if tok.kind == TokenKind::Pound {
                self.bump();
                if self.peek().is_some_and(|t| t.kind == TokenKind::Bang) {
                    self.bump();
                }
                if self.peek().is_some_and(|t| t.kind == TokenKind::OpenBracket) {
                    self.skip_balanced(TokenKind::OpenBracket, TokenKind::CloseBracket)?;
                }
            } else {
                break;
            }
        }
        Ok(())
    }

    fn skip_balanced(&mut self, open: TokenKind, close: TokenKind) -> Result<(), EnvError> {
        let start_line = self.current_line();
        if self.peek().is_none_or(|t| t.kind != open) {
            return Err(EnvError::PureEvalSyntax {
                line: start_line,
                what: "expected opening delimiter",
            });
        }
        self.bump();
        let mut depth: u32 = 1;
        while depth > 0 {
            self.tick()?;
            let Some(tok) = self.bump() else {
                return Err(EnvError::PureEvalSyntax {
                    line: start_line,
                    what: "unclosed delimiter",
                });
            };
            if tok.kind == open {
                depth = depth.saturating_add(1);
            } else if tok.kind == close {
                depth -= 1;
            }
        }
        Ok(())
    }

    fn expect_kind(&mut self, kind: TokenKind, what: &'static str) -> Result<LexTok<'a>, EnvError> {
        let line = self.current_line();
        match self.bump() {
            Some(tok) if tok.kind == kind => Ok(tok),
            _ => Err(EnvError::PureEvalSyntax { line, what }),
        }
    }

    fn expect_ident(&mut self, expected: &'static str) -> Result<(), EnvError> {
        let line = self.current_line();
        match self.bump() {
            Some(tok) if tok.kind == TokenKind::Ident && tok.text == expected => Ok(()),
            _ => Err(EnvError::PureEvalSyntax { line, what: expected }),
        }
    }

    fn parse_str_value(&mut self, arena: Arena<'a>) -> Result<&'a str, EnvError> {
        let line = self.current_line();
        let Some(tok) = self.bump() else {
            return Err(EnvError::PureEvalSyntax { line, what: "expected string literal or binding" });
        };
        match tok.kind {
            TokenKind::Literal { kind: LiteralKind::Str { terminated: true }, .. } => {
                unescape_str_literal(tok.text, tok.line, arena)
            }
            TokenKind::Ident => {
                // Support `host.arch`, `host.os`, `host.triple()` or frozen `const`/`let` binding.
                if self.peek().is_some_and(|t| t.kind == TokenKind::Dot) {
                    self.bump();
                    let field = self.expect_kind(TokenKind::Ident, "expected field or method name")?;
                    if self.peek().is_some_and(|t| t.kind == TokenKind::OpenParen) {
                        self.skip_balanced(TokenKind::OpenParen, TokenKind::CloseParen)?;
                    }
                    if tok.text == "host" {
                        return match field.text {
                            "arch" => Ok(self.host.arch),
                            "os" => Ok(self.host.os),
                            "triple" => Ok(self.host.platform.triple()),
                            _ => Err(EnvError::PureEvalUnknownBinding { line: field.line }),
                        };
                    }
                    return Err(EnvError::PureEvalUnknownBinding { line: tok.line });
                }
                self.lookup_str(tok.text)
                    .ok_or(EnvError::PureEvalUnknownBinding { line: tok.line })
            }
            _ => Err(EnvError::PureEvalSyntax { line, what: "expected string expression" }),
        }
    }

    fn parse_u16_value(&mut self) -> Result<u16, EnvError> {
        let line = self.current_line();
        let Some(tok) = self.bump() else {
            return Err(EnvError::PureEvalSyntax { line, what: "expected u16 integer literal" });
        };
        match tok.kind {
            TokenKind::Literal { kind: LiteralKind::Int { .. }, .. } => {
                parse_u16_literal(tok.text).ok_or(EnvError::PureEvalSyntax {
                    line,
                    what: "integer literal out of u16 range",
                })
            }
            _ => Err(EnvError::PureEvalSyntax { line, what: "expected u16 integer literal" }),
        }
    }

    fn parse_bool_expr(&mut self) -> Result<bool, EnvError> {
        self.tick()?;
        let line = self.current_line();
        let neg = if self.peek().is_some_and(|t| t.kind == TokenKind::Bang) {
            self.bump();
            true
        } else {
            false
        };
        let Some(tok) = self.bump() else {
            return Err(EnvError::PureEvalSyntax { line, what: "expected boolean condition" });
        };
        let base = if tok.kind == TokenKind::Ident && tok.text == "true" {
            true
        } else if tok.kind == TokenKind::Ident && tok.text == "false" {
            false
        } else if tok.kind == TokenKind::Ident
            && self.peek().is_some_and(|t| t.kind == TokenKind::Dot)
        {
            self.bump();
            let method = self.expect_kind(TokenKind::Ident, "expected target predicate method")?;
            if self.peek().is_some_and(|t| t.kind == TokenKind::OpenParen) {
                self.skip_balanced(TokenKind::OpenParen, TokenKind::CloseParen)?;
            }
            match method.text {
                "is_darwin" => self.host.is_darwin(),
                "is_linux" => self.host.is_linux(),
                "is_bare_metal" => self.host.is_bare_metal(),
                _ => {
                    return Err(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown Target predicate (expected is_darwin, is_linux, or is_bare_metal)",
                    });
                }
            }
        } else {
            return Err(EnvError::PureEvalSyntax { line, what: "unsupported pure boolean condition" });
        };
        Ok(if neg { !base } else { base })
    }

    fn parse_const_or_let_binding(&mut self, arena: Arena<'a>) -> Result<bool, EnvError> {
        let Some(tok) = self.peek() else {
            return Ok(false);
        };
        if tok.kind != TokenKind::Ident || (tok.text != "const" && tok.text != "let") {
            return Ok(false);
        }
        self.bump();
        if self.peek().is_some_and(|t| t.kind == TokenKind::Ident && t.text == "mut") {
            self.bump();
        }
        let name = self.expect_kind(TokenKind::Ident, "expected binding name")?;
        // Skip optional `: Type` annotation up to `=`.
        while let Some(next) = self.peek() {
            self.tick()?;
            if next.kind == TokenKind::Eq {
                self.bump();
                break;
            }
            if next.kind == TokenKind::Semi {
                return Err(EnvError::PureEvalSyntax {
                    line: next.line,
                    what: "expected `=` in binding",
                });
            }
            self.bump();
        }
        // Only capture string bindings here; builder-typed `let` is handled in body statements.
        let save = self.pos;
        if let Ok(val) = self.parse_str_value(arena) {
            self.expect_kind(TokenKind::Semi, "expected `;` after string binding")?;
            self.bind_str(arena, name.text, val)?;
            return Ok(true);
        }
        // Restore so caller can handle builder `let env = Env::new()...;`.
        self.pos = save.saturating_sub(2);
        Ok(false)
    }

    /// Scans top-level `const` bindings and enters `fn <fn_name>(...) -> ... { ... }`.
    fn seek_entry_fn(&mut self, fn_name: &'static str, arena: Arena<'a>) -> Result<(), EnvError> {
        while self.peek().is_some() {
            self.tick()?;
            self.skip_attributes()?;
            let Some(tok) = self.peek() else { break };

            if tok.kind == TokenKind::Ident && tok.text == "use" {
                while let Some(t) = self.bump() {
                    self.tick()?;
                    if t.kind == TokenKind::Semi {
                        break;
                    }
                }
                continue;
            }
            if tok.kind == TokenKind::Ident && tok.text == "pub" {
                self.bump();
                continue;
            }
            if tok.kind == TokenKind::Ident && tok.text == "const" {
                if self.parse_const_or_let_binding(arena)? {
                    continue;
                }
            }
            if tok.kind == TokenKind::Ident && tok.text == "fn" {
                self.bump();
                let name = self.expect_kind(TokenKind::Ident, "expected function name")?;
                // Skip `(params)` and optional `-> RetType` up to `{`.
                while let Some(next) = self.peek() {
                    self.tick()?;
                    if next.kind == TokenKind::OpenBrace {
                        break;
                    }
                    self.bump();
                }
                if name.text == fn_name {
                    self.expect_kind(TokenKind::OpenBrace, "expected `{` opening function body")?;
                    return Ok(());
                }
                self.skip_balanced(TokenKind::OpenBrace, TokenKind::CloseBrace)?;
                continue;
            }
            self.bump();
        }
        Err(EnvError::PureEvalSyntax {
            line: 1,
            what: "missing required `#[blaze::pure]` entrypoint function",
        })
    }

    fn parse_pkg_arg(&mut self, arena: Arena<'a>) -> Result<PkgSpec<'a>, EnvError> {
        let line = self.current_line();
        self.expect_ident("Pkg")?;
        self.expect_kind(TokenKind::Colon, "expected `::` after `Pkg`")?;
        self.expect_kind(TokenKind::Colon, "expected `::` after `Pkg`")?;
        let ctor = self.expect_kind(TokenKind::Ident, "expected `Pkg` constructor")?;
        self.expect_kind(TokenKind::OpenParen, "expected `(` after `Pkg::<ctor>`")?;
        let name = self.parse_str_value(arena)?;
        self.expect_kind(TokenKind::Comma, "expected `,` between package name and version")?;
        let version = self.parse_str_value(arena)?;
        if self.peek().is_some_and(|t| t.kind == TokenKind::Comma) {
            self.bump();
        }
        self.expect_kind(TokenKind::CloseParen, "expected `)` closing `Pkg` constructor")?;

        let source = match ctor.text {
            "attested" => PkgSource::Attested,
            "release" => PkgSource::Release,
            "registry" => PkgSource::Registry,
            "repo" => PkgSource::Repo,
            _ => {
                return Err(EnvError::PureEvalSyntax {
                    line,
                    what: "unknown `Pkg` constructor (expected attested, release, registry, or repo)",
                });
            }
        };
        let mut pkg = PkgSpec {
            name,
            source,
            version_req: version,
            bin: "",
            target: self.host.platform,
            cap_profile: CapProfile::Workspace,
        };

        // Optional fluent `.bin("...")` / `.cap("...")` modifiers on `Pkg`.
        while self.peek().is_some_and(|t| t.kind == TokenKind::Dot) {
            self.tick()?;
            self.bump();
            let method = self.expect_kind(TokenKind::Ident, "expected `Pkg` method")?;
            self.expect_kind(TokenKind::OpenParen, "expected `(`")?;
            match method.text {
                "bin" => {
                    pkg.bin = self.parse_str_value(arena)?;
                }
                "cap" => {
                    let raw = self.parse_str_value(arena)?;
                    pkg.cap_profile = CapProfile::parse(raw).ok_or(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown capability profile in `.cap(..)`",
                    })?;
                }
                "target" => {
                    let raw = self.parse_str_value(arena)?;
                    pkg.target = HostPlatform::parse(raw).ok_or(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown target in `.target(..)`",
                    })?;
                }
                _ => {
                    return Err(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown `Pkg` modifier method",
                    });
                }
            }
            if self.peek().is_some_and(|t| t.kind == TokenKind::Comma) {
                self.bump();
            }
            self.expect_kind(TokenKind::CloseParen, "expected `)`")?;
        }
        Ok(pkg)
    }

    fn apply_env_chain(&mut self, env: &mut RepoEnv<'a>, arena: Arena<'a>) -> Result<(), EnvError> {
        while self.peek().is_some_and(|t| t.kind == TokenKind::Dot) {
            self.tick()?;
            self.bump();
            let method = self.expect_kind(TokenKind::Ident, "expected `Env` method name")?;
            self.expect_kind(TokenKind::OpenParen, "expected `(`")?;
            match method.text {
                "blaze" => {
                    env.blaze_version = self.parse_str_value(arena)?;
                }
                "pkg" => {
                    let pkg = self.parse_pkg_arg(arena)?;
                    env.packages.try_push(&arena, pkg).map_err(|_| EnvError::AllocFailed)?;
                }
                "var" => {
                    let key = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,` in `.var(k, v)`")?;
                    let value = self.parse_str_value(arena)?;
                    let updated = core::mem::take(env).with_var(arena, key, value)?;
                    *env = updated;
                }
                "rule" => {
                    let name = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,` in `.rule(name, program)`")?;
                    let program = self.parse_str_value(arena)?;
                    let rule = BuildRule {
                        name,
                        inputs: FrameVec::new(),
                        outputs: FrameVec::new(),
                        action: RuleAction {
                            program,
                            args: FrameVec::new(),
                            deterministic: true,
                        },
                    };
                    env.rules.try_push(&arena, rule).map_err(|_| EnvError::AllocFailed)?;
                }
                _ => {
                    return Err(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown `Env` builder method",
                    });
                }
            }
            if self.peek().is_some_and(|t| t.kind == TokenKind::Comma) {
                self.bump();
            }
            self.expect_kind(TokenKind::CloseParen, "expected `)`")?;
        }
        Ok(())
    }

    fn eval_env_block(&mut self, env: &mut RepoEnv<'a>, arena: Arena<'a>) -> Result<(), EnvError> {
        while let Some(tok) = self.peek() {
            self.tick()?;
            if tok.kind == TokenKind::CloseBrace {
                self.bump();
                return Ok(());
            }
            if tok.kind == TokenKind::Semi {
                self.bump();
                continue;
            }
            if tok.kind == TokenKind::Ident && tok.text == "if" {
                self.bump();
                let cond = self.parse_bool_expr()?;
                self.expect_kind(TokenKind::OpenBrace, "expected `{` after `if` condition")?;
                if cond {
                    self.eval_env_block(env, arena)?;
                } else {
                    self.pos = self.pos.saturating_sub(1);
                    self.skip_balanced(TokenKind::OpenBrace, TokenKind::CloseBrace)?;
                }
                if self.peek().is_some_and(|t| t.kind == TokenKind::Ident && t.text == "else") {
                    self.bump();
                    if self.peek().is_some_and(|t| t.kind == TokenKind::OpenBrace) {
                        if cond {
                            self.skip_balanced(TokenKind::OpenBrace, TokenKind::CloseBrace)?;
                        } else {
                            self.bump();
                            self.eval_env_block(env, arena)?;
                        }
                    } else if self.peek().is_some_and(|t| t.kind == TokenKind::Ident && t.text == "if") {
                        if cond {
                            // Skip trailing `else if ... { ... }` chain.
                            self.skip_else_if_chain()?;
                        }
                    }
                }
                continue;
            }
            if tok.kind == TokenKind::Ident && (tok.text == "const" || tok.text == "let") {
                let save = self.pos;
                if let Some(after_let) = self.peek_at(1)
                    && after_let.kind == TokenKind::Ident
                    && after_let.text != "mut"
                    && self.peek_at(2).is_some_and(|t| t.kind == TokenKind::Eq)
                    && self.peek_at(3).is_some_and(|t| {
                        matches!(
                            t.kind,
                            TokenKind::Literal { kind: LiteralKind::Str { .. }, .. }
                        )
                    })
                {
                    if self.parse_const_or_let_binding(arena)? {
                        continue;
                    }
                }
                // `let mut e = Env::new()...;`
                self.pos = save;
                self.bump();
                if self.peek().is_some_and(|t| t.kind == TokenKind::Ident && t.text == "mut") {
                    self.bump();
                }
                self.expect_kind(TokenKind::Ident, "expected local variable name")?;
                self.expect_kind(TokenKind::Eq, "expected `=`")?;
                continue;
            }
            if tok.kind == TokenKind::Ident && tok.text == "Env" {
                self.bump();
                self.expect_kind(TokenKind::Colon, "expected `::` after `Env`")?;
                self.expect_kind(TokenKind::Colon, "expected `::` after `Env`")?;
                self.expect_ident("new")?;
                self.expect_kind(TokenKind::OpenParen, "expected `(`")?;
                self.expect_kind(TokenKind::CloseParen, "expected `)`")?;
                self.apply_env_chain(env, arena)?;
                continue;
            }
            if tok.kind == TokenKind::Ident {
                // Local builder variable mutation (`e = e.var(...)` or `e.var(...)` or final `e`).
                self.bump();
                if self.peek().is_some_and(|t| t.kind == TokenKind::Eq) {
                    self.bump();
                    continue;
                }
                if self.peek().is_some_and(|t| t.kind == TokenKind::Dot) {
                    self.apply_env_chain(env, arena)?;
                }
                continue;
            }
            return Err(EnvError::PureEvalSyntax {
                line: tok.line,
                what: "unexpected token in `env(host: Target) -> Env` body",
            });
        }
        Err(EnvError::PureEvalSyntax {
            line: self.current_line(),
            what: "unclosed `{` in `env` function",
        })
    }

    fn skip_else_if_chain(&mut self) -> Result<(), EnvError> {
        loop {
            self.tick()?;
            if self.peek().is_some_and(|t| t.kind == TokenKind::Ident && t.text == "if") {
                self.bump();
                let _ = self.parse_bool_expr()?;
                self.skip_balanced(TokenKind::OpenBrace, TokenKind::CloseBrace)?;
                if self.peek().is_some_and(|t| t.kind == TokenKind::Ident && t.text == "else") {
                    self.bump();
                    continue;
                }
                break;
            } else if self.peek().is_some_and(|t| t.kind == TokenKind::OpenBrace) {
                self.skip_balanced(TokenKind::OpenBrace, TokenKind::CloseBrace)?;
                break;
            } else {
                break;
            }
        }
        Ok(())
    }

    fn apply_home_chain(&mut self, home: &mut HomeSpec<'a>, arena: Arena<'a>) -> Result<(), EnvError> {
        while self.peek().is_some_and(|t| t.kind == TokenKind::Dot) {
            self.tick()?;
            self.bump();
            let method = self.expect_kind(TokenKind::Ident, "expected `Home` method name")?;
            self.expect_kind(TokenKind::OpenParen, "expected `(`")?;
            match method.text {
                "blaze" => {
                    home.blaze_version = self.parse_str_value(arena)?;
                }
                "pkg" => {
                    let pkg = self.parse_pkg_arg(arena)?;
                    home.packages.try_push(&arena, pkg).map_err(|_| EnvError::AllocFailed)?;
                }
                "var" => {
                    let key = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,` in `.var(k, v)`")?;
                    let value = self.parse_str_value(arena)?;
                    let updated = core::mem::take(home).with_var(arena, key, value)?;
                    *home = updated;
                }
                "dotfile" => {
                    let rel_path = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,` in `.dotfile(path, content)`")?;
                    let content = self.parse_str_value(arena)?;
                    let mode = if self.peek().is_some_and(|t| t.kind == TokenKind::Comma) {
                        self.bump();
                        let bits = self.parse_u16_value()?;
                        FileMode::new(bits).ok_or(EnvError::PureEvalSyntax {
                            line: method.line,
                            what: "invalid POSIX file mode in `.dotfile`",
                        })?
                    } else {
                        FileMode::FILE_644
                    };
                    let dot = DotfileSpec {
                        rel_path,
                        content_blake3: Digest32::from_bytes(blaze_blake3::hash(content.as_bytes())),
                        mode,
                    };
                    let updated = core::mem::take(home).with_dotfile(arena, dot)?;
                    *home = updated;
                }
                "shell" => {
                    let raw = self.parse_str_value(arena)?;
                    let shell = ShellKind::parse(raw).ok_or(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown shell in `.shell(..)` (expected bash, zsh, or fish)",
                    })?;
                    let updated = core::mem::take(home).with_shell(arena, shell)?;
                    *home = updated;
                }
                "service" => {
                    let name = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,` in `.service(name, exec)`")?;
                    let exec_path = self.parse_str_value(arena)?;
                    let svc = ServiceSpec {
                        name,
                        exec_path,
                        args_hash: Digest32::from_bytes(blaze_blake3::hash(exec_path.as_bytes())),
                        cap_profile: CapProfile::Workspace,
                        auto_start: true,
                    };
                    let updated = core::mem::take(home).with_service(arena, svc)?;
                    *home = updated;
                }
                _ => {
                    return Err(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown `Home` builder method",
                    });
                }
            }
            if self.peek().is_some_and(|t| t.kind == TokenKind::Comma) {
                self.bump();
            }
            self.expect_kind(TokenKind::CloseParen, "expected `)`")?;
        }
        Ok(())
    }

    fn eval_home_block(&mut self, home: &mut HomeSpec<'a>, arena: Arena<'a>) -> Result<(), EnvError> {
        while let Some(tok) = self.peek() {
            self.tick()?;
            if tok.kind == TokenKind::CloseBrace {
                self.bump();
                return Ok(());
            }
            if tok.kind == TokenKind::Semi {
                self.bump();
                continue;
            }
            if tok.kind == TokenKind::Ident && tok.text == "if" {
                self.bump();
                let cond = self.parse_bool_expr()?;
                self.expect_kind(TokenKind::OpenBrace, "expected `{` after `if`")?;
                if cond {
                    self.eval_home_block(home, arena)?;
                } else {
                    self.pos = self.pos.saturating_sub(1);
                    self.skip_balanced(TokenKind::OpenBrace, TokenKind::CloseBrace)?;
                }
                if self.peek().is_some_and(|t| t.kind == TokenKind::Ident && t.text == "else") {
                    self.bump();
                    if self.peek().is_some_and(|t| t.kind == TokenKind::OpenBrace) {
                        if cond {
                            self.skip_balanced(TokenKind::OpenBrace, TokenKind::CloseBrace)?;
                        } else {
                            self.bump();
                            self.eval_home_block(home, arena)?;
                        }
                    } else if cond {
                        self.skip_else_if_chain()?;
                    }
                }
                continue;
            }
            if tok.kind == TokenKind::Ident && tok.text == "Home" {
                self.bump();
                self.expect_kind(TokenKind::Colon, "expected `::`")?;
                self.expect_kind(TokenKind::Colon, "expected `::`")?;
                self.expect_ident("new")?;
                self.expect_kind(TokenKind::OpenParen, "expected `(`")?;
                self.expect_kind(TokenKind::CloseParen, "expected `)`")?;
                self.apply_home_chain(home, arena)?;
                continue;
            }
            if tok.kind == TokenKind::Ident && (tok.text == "const" || tok.text == "let") {
                if self.parse_const_or_let_binding(arena)? {
                    continue;
                }
                self.bump();
                if self.peek().is_some_and(|t| t.kind == TokenKind::Ident && t.text == "mut") {
                    self.bump();
                }
                self.expect_kind(TokenKind::Ident, "expected local name")?;
                self.expect_kind(TokenKind::Eq, "expected `=`")?;
                continue;
            }
            if tok.kind == TokenKind::Ident {
                self.bump();
                if self.peek().is_some_and(|t| t.kind == TokenKind::Eq) {
                    self.bump();
                    continue;
                }
                if self.peek().is_some_and(|t| t.kind == TokenKind::Dot) {
                    self.apply_home_chain(home, arena)?;
                }
                continue;
            }
            return Err(EnvError::PureEvalSyntax {
                line: tok.line,
                what: "unexpected token in `home` body",
            });
        }
        Err(EnvError::PureEvalSyntax {
            line: self.current_line(),
            what: "unclosed `{` in `home` function",
        })
    }

    fn apply_system_chain(
        &mut self,
        sys: &mut SystemSpec<'a>,
        arena: Arena<'a>,
    ) -> Result<(), EnvError> {
        while self.peek().is_some_and(|t| t.kind == TokenKind::Dot) {
            self.tick()?;
            self.bump();
            let method = self.expect_kind(TokenKind::Ident, "expected `System` method name")?;
            self.expect_kind(TokenKind::OpenParen, "expected `(`")?;
            match method.text {
                "hostname" => {
                    sys.hostname = self.parse_str_value(arena)?;
                }
                "blaze" => {
                    sys.blaze_version = self.parse_str_value(arena)?;
                }
                "pkg" => {
                    let pkg = self.parse_pkg_arg(arena)?;
                    sys.packages.try_push(&arena, pkg).map_err(|_| EnvError::AllocFailed)?;
                }
                "service" => {
                    let name = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,` in `.service(name, exec)`")?;
                    let exec_path = self.parse_str_value(arena)?;
                    let svc = ServiceSpec {
                        name,
                        exec_path,
                        args_hash: Digest32::from_bytes(blaze_blake3::hash(exec_path.as_bytes())),
                        cap_profile: CapProfile::Full,
                        auto_start: true,
                    };
                    let placeholder = SystemSpec::new(sys.platform);
                    let prev = core::mem::replace(sys, placeholder);
                    *sys = prev.with_service(arena, svc)?;
                }
                "darwin_default" => {
                    let domain = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,`")?;
                    let key = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,`")?;
                    let value = self.parse_str_value(arena)?;
                    let placeholder = SystemSpec::new(sys.platform);
                    let prev = core::mem::replace(sys, placeholder);
                    *sys = prev.with_darwin_default(arena, DarwinDefaultSpec { domain, key, value })?;
                }
                "sysctl" => {
                    let key = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,`")?;
                    let value = self.parse_str_value(arena)?;
                    let placeholder = SystemSpec::new(sys.platform);
                    let prev = core::mem::replace(sys, placeholder);
                    *sys = prev.with_sysctl(arena, SysctlSpec { key, value })?;
                }
                "firewall_port" => {
                    let port = self.parse_u16_value()?;
                    let (proto_udp, allow_ixtp) = if self.peek().is_some_and(|t| t.kind == TokenKind::Comma) {
                        self.bump();
                        let proto = self.parse_str_value(arena)?;
                        match proto {
                            "udp" => (true, false),
                            "ixtp" => (true, true),
                            "tcp" => (false, false),
                            _ => {
                                return Err(EnvError::PureEvalSyntax {
                                    line: method.line,
                                    what: "unknown protocol in `.firewall_port` (expected tcp, udp, or ixtp)",
                                });
                            }
                        }
                    } else {
                        (false, false)
                    };
                    let placeholder = SystemSpec::new(sys.platform);
                    let prev = core::mem::replace(sys, placeholder);
                    *sys = prev.with_firewall_port(
                        arena,
                        FirewallPortSpec { port, proto_udp, allow_ixtp },
                    )?;
                }
                "bare_metal" => {
                    let nic_driver = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,`")?;
                    let nvme_cas_mount = self.parse_str_value(arena)?;
                    sys.bare_metal = Some(BareMetalSpec {
                        nic_driver,
                        nvme_cas_mount,
                        cap_root_policy: CapProfile::ReadOnly,
                    });
                }
                "home" => {
                    // Embed `Home::new()...` inline inside `System`.
                    self.expect_ident("Home")?;
                    self.expect_kind(TokenKind::Colon, "expected `::`")?;
                    self.expect_kind(TokenKind::Colon, "expected `::`")?;
                    self.expect_ident("new")?;
                    self.expect_kind(TokenKind::OpenParen, "expected `(`")?;
                    self.expect_kind(TokenKind::CloseParen, "expected `)`")?;
                    let mut embedded = HomeSpec::new();
                    self.apply_home_chain(&mut embedded, arena)?;
                    sys.embedded_home = Some(embedded);
                }
                _ => {
                    return Err(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown `System` builder method",
                    });
                }
            }
            if self.peek().is_some_and(|t| t.kind == TokenKind::Comma) {
                self.bump();
            }
            self.expect_kind(TokenKind::CloseParen, "expected `)`")?;
        }
        Ok(())
    }

    fn eval_system_block(
        &mut self,
        sys: &mut SystemSpec<'a>,
        arena: Arena<'a>,
    ) -> Result<(), EnvError> {
        while let Some(tok) = self.peek() {
            self.tick()?;
            if tok.kind == TokenKind::CloseBrace {
                self.bump();
                return Ok(());
            }
            if tok.kind == TokenKind::Semi {
                self.bump();
                continue;
            }
            if tok.kind == TokenKind::Ident && tok.text == "if" {
                self.bump();
                let cond = self.parse_bool_expr()?;
                self.expect_kind(TokenKind::OpenBrace, "expected `{` after `if`")?;
                if cond {
                    self.eval_system_block(sys, arena)?;
                } else {
                    self.pos = self.pos.saturating_sub(1);
                    self.skip_balanced(TokenKind::OpenBrace, TokenKind::CloseBrace)?;
                }
                if self.peek().is_some_and(|t| t.kind == TokenKind::Ident && t.text == "else") {
                    self.bump();
                    if self.peek().is_some_and(|t| t.kind == TokenKind::OpenBrace) {
                        if cond {
                            self.skip_balanced(TokenKind::OpenBrace, TokenKind::CloseBrace)?;
                        } else {
                            self.bump();
                            self.eval_system_block(sys, arena)?;
                        }
                    } else if cond {
                        self.skip_else_if_chain()?;
                    }
                }
                continue;
            }
            if tok.kind == TokenKind::Ident && tok.text == "System" {
                self.bump();
                self.expect_kind(TokenKind::Colon, "expected `::`")?;
                self.expect_kind(TokenKind::Colon, "expected `::`")?;
                self.expect_ident("new")?;
                self.skip_balanced(TokenKind::OpenParen, TokenKind::CloseParen)?;
                self.apply_system_chain(sys, arena)?;
                continue;
            }
            if tok.kind == TokenKind::Ident && (tok.text == "const" || tok.text == "let") {
                if self.parse_const_or_let_binding(arena)? {
                    continue;
                }
                self.bump();
                if self.peek().is_some_and(|t| t.kind == TokenKind::Ident && t.text == "mut") {
                    self.bump();
                }
                self.expect_kind(TokenKind::Ident, "expected local name")?;
                self.expect_kind(TokenKind::Eq, "expected `=`")?;
                continue;
            }
            if tok.kind == TokenKind::Ident {
                self.bump();
                if self.peek().is_some_and(|t| t.kind == TokenKind::Eq) {
                    self.bump();
                    continue;
                }
                if self.peek().is_some_and(|t| t.kind == TokenKind::Dot) {
                    self.apply_system_chain(sys, arena)?;
                }
                continue;
            }
            return Err(EnvError::PureEvalSyntax {
                line: tok.line,
                what: "unexpected token in `system` body",
            });
        }
        Err(EnvError::PureEvalSyntax {
            line: self.current_line(),
            what: "unclosed `{` in `system` function",
        })
    }
}

/// Evaluates a pure deterministic `<repo>/blaze.rs` file into a canonical [`RepoEnv`].
pub fn eval_env_source<'a>(
    source: &'a str,
    host: Target,
    budget: PureEvalBudget,
    arena: Arena<'a>,
) -> Result<RepoEnv<'a>, EnvError> {
    let mut eval = PureBlazeEval::new(source, host, budget, arena)?;
    eval.seek_entry_fn("env", arena)?;
    let mut env = RepoEnv::new();
    eval.eval_env_block(&mut env, arena)?;
    env.canonicalize();
    Ok(env)
}

/// Evaluates a pure deterministic `~/.blaze/home.rs` file into a canonical [`HomeSpec`].
pub fn eval_home_source<'a>(
    source: &'a str,
    host: Target,
    budget: PureEvalBudget,
    arena: Arena<'a>,
) -> Result<HomeSpec<'a>, EnvError> {
    let mut eval = PureBlazeEval::new(source, host, budget, arena)?;
    eval.seek_entry_fn("home", arena)?;
    let mut home = HomeSpec::new();
    eval.eval_home_block(&mut home, arena)?;
    home.canonicalize();
    Ok(home)
}

/// Evaluates a pure deterministic `system.rs` file into a canonical [`SystemSpec`].
pub fn eval_system_source<'a>(
    source: &'a str,
    host: Target,
    budget: PureEvalBudget,
    arena: Arena<'a>,
) -> Result<SystemSpec<'a>, EnvError> {
    let mut eval = PureBlazeEval::new(source, host, budget, arena)?;
    eval.seek_entry_fn("system", arena)?;
    let mut sys = SystemSpec::new(host.platform);
    eval.eval_system_block(&mut sys, arena)?;
    sys.canonicalize();
    Ok(sys)
}

fn unescape_str_literal<'a>(
    raw: &'a str,
    line: u32,
    arena: Arena<'a>,
) -> Result<&'a str, EnvError> {
    let inner = raw
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .ok_or(EnvError::PureEvalSyntax { line, what: "invalid string literal quotes" })?;
    if !inner.contains('\\') {
        return Ok(inner);
    }
    let mut out = FrameString::new();
    let bytes = inner.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i += 1;
            let Some(&esc) = bytes.get(i) else {
                return Err(EnvError::PureEvalSyntax { line, what: "trailing backslash in string" });
            };
            let ch = match esc {
                b'n' => '\n',
                b'r' => '\r',
                b't' => '\t',
                b'\\' => '\\',
                b'"' => '"',
                b'\'' => '\'',
                b'0' => '\0',
                _ => {
                    return Err(EnvError::PureEvalSyntax {
                        line,
                        what: "unsupported string escape sequence",
                    });
                }
            };
            out.try_push(&arena, ch).map_err(|_| EnvError::AllocFailed)?;
            i += 1;
        } else {
            let tail = inner.get(i..).unwrap_or("");
            let Some(ch) = tail.chars().next() else { break };
            out.try_push(&arena, ch).map_err(|_| EnvError::AllocFailed)?;
            i += ch.len_utf8();
        }
    }
    Ok(out.into_str())
}

fn parse_u16_literal(raw: &str) -> Option<u16> {
    let clean = raw.trim();
    if let Some(oct) = clean.strip_prefix("0o") {
        let mut val: u16 = 0;
        let mut saw_digit = false;
        for &b in oct.as_bytes() {
            if b == b'_' {
                continue;
            }
            if !(b'0'..=b'7').contains(&b) {
                return None;
            }
            saw_digit = true;
            val = val.checked_mul(8)?.checked_add(u16::from(b - b'0'))?;
        }
        return if saw_digit { Some(val) } else { None };
    }
    let mut val: u16 = 0;
    let mut saw_digit = false;
    for &b in clean.as_bytes() {
        if b == b'_' {
            continue;
        }
        if !b.is_ascii_digit() {
            return None;
        }
        saw_digit = true;
        val = val.checked_mul(10)?.checked_add(u16::from(b - b'0'))?;
    }
    if saw_digit { Some(val) } else { None }
}
