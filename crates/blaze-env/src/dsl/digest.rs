//! Canonical manifest and generation digests and the pure evaluation cache key.

#![blaze::sans_io]

use super::{HomeSpec, PkgSpec, ReadOnlyTree, RepoEnv, ServiceSpec, SystemSpec};
use crate::types::{Digest32, EvalCacheKey, ManifestDigest, SystemDigest, Target};

impl<'a> RepoEnv<'a> {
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
            for inp in rule.inputs {
                hash_str(&mut h, inp);
            }
            hash_usize(&mut h, rule.outputs.len());
            for outp in rule.outputs {
                hash_str(&mut h, outp);
            }
            hash_str(&mut h, rule.action.program);
            hash_usize(&mut h, rule.action.args.len());
            for arg in rule.action.args {
                hash_str(&mut h, arg);
            }
            h.update(&[u8::from(rule.action.deterministic)]);
        }
        ManifestDigest::from_bytes(h.finalize())
    }
}

impl<'a> HomeSpec<'a> {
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

impl<'a> SystemSpec<'a> {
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
