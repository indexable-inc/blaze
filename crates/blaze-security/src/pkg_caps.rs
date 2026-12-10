//! Compile-Time Dependency Capability Sandboxing.
//!
//! Enforces strict per-package capability policies (`Net | Fs | Env | Proc | Clock | Unsafe | Ffi`)
//! across both direct use sites and transitive dependency graphs before a build is permitted to
//! succeed. Any observed package lacking an explicit policy defaults to fail-closed
//! [`CapMask::PURE`] with `allow_transitive_escalation = false`.

#![blaze::sans_io]

use core::fmt;

use bstd::brand::LinearGuard;
use bstd::cap::{Alloc, DropWith, String, Vec};
use bstd::toml::{Document, Item, Limits};

/// Domain separator for canonical capability sandbox proof digests.
pub const CAP_SANDBOX_PROOF_DOMAIN: &[u8] = b"blaze-cap-sandbox-v1\0";

/// Distinct ambient or privileged capabilities a package can invoke.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum CapKind {
    Net = 0,
    Fs = 1,
    Env = 2,
    Proc = 3,
    Clock = 4,
    Unsafe = 5,
    Ffi = 6,
}

impl CapKind {
    /// All capability kinds in canonical bit order.
    pub const ALL: [CapKind; 7] = [
        CapKind::Net,
        CapKind::Fs,
        CapKind::Env,
        CapKind::Proc,
        CapKind::Clock,
        CapKind::Unsafe,
        CapKind::Ffi,
    ];

    /// Single-bit mask position for this capability inside [`CapMask`].
    #[inline]
    #[must_use]
    pub const fn bit(self) -> u16 {
        match self {
            CapKind::Net => 1u16 << 0,
            CapKind::Fs => 1u16 << 1,
            CapKind::Env => 1u16 << 2,
            CapKind::Proc => 1u16 << 3,
            CapKind::Clock => 1u16 << 4,
            CapKind::Unsafe => 1u16 << 5,
            CapKind::Ffi => 1u16 << 6,
        }
    }

    /// Canonical lowercase manifest/diagnostic name.
    #[inline]
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            CapKind::Net => "net",
            CapKind::Fs => "fs",
            CapKind::Env => "env",
            CapKind::Proc => "proc",
            CapKind::Clock => "clock",
            CapKind::Unsafe => "unsafe",
            CapKind::Ffi => "ffi",
        }
    }

    /// Parses a manifest capability token strictly (exact lowercase ASCII match).
    #[inline]
    #[must_use]
    pub fn from_name(name: &str) -> Option<CapKind> {
        match name {
            "net" => Some(CapKind::Net),
            "fs" => Some(CapKind::Fs),
            "env" => Some(CapKind::Env),
            "proc" => Some(CapKind::Proc),
            "clock" => Some(CapKind::Clock),
            "unsafe" => Some(CapKind::Unsafe),
            "ffi" => Some(CapKind::Ffi),
            _ => None,
        }
    }
}

impl fmt::Display for CapKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Bitset of [`CapKind`] values packed into a single `u16`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CapMask(pub u16);

impl CapMask {
    /// Zero capabilities allowed (pure computation only).
    pub const PURE: CapMask = CapMask(0);

    /// All 7 known capabilities allowed.
    pub const ALL: CapMask = CapMask(
        CapKind::Net.bit()
            | CapKind::Fs.bit()
            | CapKind::Env.bit()
            | CapKind::Proc.bit()
            | CapKind::Clock.bit()
            | CapKind::Unsafe.bit()
            | CapKind::Ffi.bit(),
    );

    /// Constructs a mask containing a single capability.
    #[inline]
    #[must_use]
    pub const fn of(kind: CapKind) -> CapMask {
        CapMask(kind.bit())
    }

    /// Validates raw bitmask bits, refusing any unknown reserved bits.
    #[inline]
    #[must_use]
    pub const fn from_raw(bits: u16) -> Option<CapMask> {
        if (bits & !Self::ALL.0) != 0 {
            None
        } else {
            Some(CapMask(bits))
        }
    }

    /// Raw packed `u16` representation.
    #[inline]
    #[must_use]
    pub const fn bits(self) -> u16 {
        self.0
    }

    /// Returns `true` when zero capabilities are set (`CapMask::PURE`).
    #[inline]
    #[must_use]
    pub const fn is_pure(self) -> bool {
        self.0 == 0
    }

    /// Returns `true` if `kind` is set in this mask.
    #[inline]
    #[must_use]
    pub const fn contains(self, kind: CapKind) -> bool {
        (self.0 & kind.bit()) != 0
    }

    /// Returns `true` if every bit in `other` is set in `self`.
    #[inline]
    #[must_use]
    pub const fn contains_mask(self, other: CapMask) -> bool {
        (self.0 & other.0) == other.0
    }

    /// Adds a capability to the mask.
    #[inline]
    #[must_use]
    pub const fn with(self, kind: CapKind) -> CapMask {
        CapMask(self.0 | kind.bit())
    }

    /// Bitwise union of two masks.
    #[inline]
    #[must_use]
    pub const fn union(self, other: CapMask) -> CapMask {
        CapMask(self.0 | other.0)
    }

    /// Capabilities present in `self` but NOT in `other` (`self & !other`).
    #[inline]
    #[must_use]
    pub const fn difference(self, other: CapMask) -> CapMask {
        CapMask(self.0 & !other.0)
    }
}

impl fmt::Display for CapMask {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_pure() {
            return f.write_str("pure");
        }
        let mut first = true;
        for kind in CapKind::ALL {
            if self.contains(kind) {
                if !first {
                    f.write_str("|")?;
                }
                f.write_str(kind.name())?;
                first = false;
            }
        }
        Ok(())
    }
}

/// Declared capability policy for one package, typically parsed from manifest metadata.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct PackageCapPolicy {
    pub package_name: String,
    pub allowed: CapMask,
    pub allow_transitive_escalation: bool,
}

impl fmt::Debug for PackageCapPolicy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PackageCapPolicy")
            .field("package_name", &self.package_name.as_str())
            .field("allowed", &self.allowed)
            .field("allow_transitive_escalation", &self.allow_transitive_escalation)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for PackageCapPolicy {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { package_name, allowed: _, allow_transitive_escalation: _ } = self;
        package_name.drop_with(alloc);
    }
}

/// Single observed capability use site inside a package.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct CapUseSite {
    pub fn_path: String,
    pub cap: CapKind,
    pub def_hash: [u8; 32],
}

impl fmt::Debug for CapUseSite {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CapUseSite")
            .field("fn_path", &self.fn_path.as_str())
            .field("cap", &self.cap)
            .field("def_hash", &self.def_hash)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for CapUseSite {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { fn_path, cap: _, def_hash: _ } = self;
        fn_path.drop_with(alloc);
    }
}

/// Compiler-observed direct capability uses and direct dependency names for one package.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct ObservedPackageCaps {
    pub package_name: String,
    pub direct_uses: Vec<CapUseSite>,
    pub dep_names: Vec<String>,
}

impl fmt::Debug for ObservedPackageCaps {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ObservedPackageCaps")
            .field("package_name", &self.package_name.as_str())
            .field("direct_uses", &self.direct_uses.as_slice())
            .field("dep_count", &self.dep_names.len())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for ObservedPackageCaps {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { package_name, direct_uses, dep_names } = self;
        package_name.drop_with(alloc);
        direct_uses.drop_with_alloc_elems(alloc);
        dep_names.drop_with_alloc_elems(alloc);
    }
}

/// Classification of a capability sandbox failure.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub enum ViolationKind {
    /// Package directly invoked an unauthorized capability.
    Direct,
    /// Package transitively reached an unauthorized capability through `via_package` while
    /// `allow_transitive_escalation == false`.
    Transitive { via_package: String },
    /// Observed package lists a dependency that is absent from `observed` (incomplete graph).
    MissingDependency { missing_dep: String },
    /// Duplicate package name found in `policies`.
    DuplicatePolicy,
    /// Duplicate package name found in `observed`.
    DuplicateObservedPackage,
}

impl fmt::Debug for ViolationKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ViolationKind::Direct => f.write_str("Direct"),
            ViolationKind::Transitive { via_package } => {
                f.debug_struct("Transitive").field("via_package", &via_package.as_str()).finish()
            }
            ViolationKind::MissingDependency { missing_dep } => f
                .debug_struct("MissingDependency")
                .field("missing_dep", &missing_dep.as_str())
                .finish(),
            ViolationKind::DuplicatePolicy => f.write_str("DuplicatePolicy"),
            ViolationKind::DuplicateObservedPackage => f.write_str("DuplicateObservedPackage"),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for ViolationKind {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            ViolationKind::Direct
            | ViolationKind::DuplicatePolicy
            | ViolationKind::DuplicateObservedPackage => {}
            ViolationKind::Transitive { via_package } => via_package.drop_with(alloc),
            ViolationKind::MissingDependency { missing_dep } => missing_dep.drop_with(alloc),
        }
    }
}

/// Detailed record of one unauthorized capability use or graph integrity failure.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct CapViolation {
    pub package: String,
    pub fn_path: String,
    pub cap: CapKind,
    pub def_hash: [u8; 32],
    pub kind: ViolationKind,
}

impl fmt::Debug for CapViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CapViolation")
            .field("package", &self.package.as_str())
            .field("fn_path", &self.fn_path.as_str())
            .field("cap", &self.cap)
            .field("def_hash", &self.def_hash)
            .field("kind", &self.kind)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for CapViolation {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { package, fn_path, cap: _, def_hash: _, kind } = self;
        package.drop_with(alloc);
        fn_path.drop_with(alloc);
        kind.drop_with(alloc);
    }
}

/// Sealed proof token minted exclusively by [`verify_capability_sandbox`] upon verifying zero
/// direct or transitive capability violations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CapSandboxProof {
    proof_digest: [u8; 32],
    verified_packages: u32,
    verified_use_sites: u32,
    workspace_caps: CapMask,
    _sealed: (),
}

impl CapSandboxProof {
    /// Deterministic BLAKE3 digest committing to all verified policies and observed use sites.
    #[inline]
    #[must_use]
    pub const fn proof_digest(&self) -> [u8; 32] {
        self.proof_digest
    }

    /// Number of observed packages verified.
    #[inline]
    #[must_use]
    pub const fn verified_packages(&self) -> u32 {
        self.verified_packages
    }

    /// Total direct capability use sites verified across the graph.
    #[inline]
    #[must_use]
    pub const fn verified_use_sites(&self) -> u32 {
        self.verified_use_sites
    }

    /// Union of all authorized capabilities observed across the workspace.
    #[inline]
    #[must_use]
    pub const fn workspace_caps(&self) -> CapMask {
        self.workspace_caps
    }
}

/// Typed failure returned when parsing package capability policies from manifest TOML metadata.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub enum PolicyParseError {
    /// Input TOML failed strict TOML 1.1 parsing.
    InvalidToml,
    /// `[package.metadata.blaze.capabilities]` was present without a valid `[package].name`.
    MissingPackageName,
    /// An unrecognized key appeared in a capability policy table.
    UnknownField { package: String, field: String },
    /// A capability string was not one of `net|fs|env|proc|clock|unsafe|ffi`.
    UnknownCapability { package: String, capability: String },
    /// A metadata field had an unexpected TOML type.
    InvalidType { package: String, field: String },
    /// The same package name was defined more than once in capability metadata.
    DuplicatePackage { package: String },
}

impl fmt::Debug for PolicyParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PolicyParseError::InvalidToml => f.write_str("InvalidToml"),
            PolicyParseError::MissingPackageName => f.write_str("MissingPackageName"),
            PolicyParseError::UnknownField { package, field } => f
                .debug_struct("UnknownField")
                .field("package", &package.as_str())
                .field("field", &field.as_str())
                .finish(),
            PolicyParseError::UnknownCapability { package, capability } => f
                .debug_struct("UnknownCapability")
                .field("package", &package.as_str())
                .field("capability", &capability.as_str())
                .finish(),
            PolicyParseError::InvalidType { package, field } => f
                .debug_struct("InvalidType")
                .field("package", &package.as_str())
                .field("field", &field.as_str())
                .finish(),
            PolicyParseError::DuplicatePackage { package } => f
                .debug_struct("DuplicatePackage")
                .field("package", &package.as_str())
                .finish(),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for PolicyParseError {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            PolicyParseError::InvalidToml | PolicyParseError::MissingPackageName => {}
            PolicyParseError::UnknownField { package, field } => {
                package.drop_with(alloc);
                field.drop_with(alloc);
            }
            PolicyParseError::UnknownCapability { package, capability } => {
                package.drop_with(alloc);
                capability.drop_with(alloc);
            }
            PolicyParseError::InvalidType { package, field } => {
                package.drop_with(alloc);
                field.drop_with(alloc);
            }
            PolicyParseError::DuplicatePackage { package } => {
                package.drop_with(alloc);
            }
        }
    }
}

fn parse_policy_table(
    pkg_name: &str,
    table: Item<'_, '_, '_>,
) -> Result<PackageCapPolicy, PolicyParseError>
using alloc: Alloc<'_>
{
    if !table.is_table() {
        return Err(PolicyParseError::InvalidType {
            package: String::from_str(pkg_name),
            field: String::from_str("capabilities"),
        });
    }
    let mut allowed = CapMask::PURE;
    let mut allow_transitive_escalation = false;

    for child in table.children() {
        match child.key() {
            "allowed" => {
                if !child.is_array() {
                    return Err(PolicyParseError::InvalidType {
                        package: String::from_str(pkg_name),
                        field: String::from_str("allowed"),
                    });
                }
                for entry in child.children() {
                    let Some(cap_str) = entry.as_str() else {
                        return Err(PolicyParseError::InvalidType {
                            package: String::from_str(pkg_name),
                            field: String::from_str("allowed"),
                        });
                    };
                    let Some(kind) = CapKind::from_name(cap_str) else {
                        return Err(PolicyParseError::UnknownCapability {
                            package: String::from_str(pkg_name),
                            capability: String::from_str(cap_str),
                        });
                    };
                    allowed = allowed.with(kind);
                }
            }
            "allow_transitive_escalation" => {
                let Some(flag) = child.as_bool() else {
                    return Err(PolicyParseError::InvalidType {
                        package: String::from_str(pkg_name),
                        field: String::from_str("allow_transitive_escalation"),
                    });
                };
                allow_transitive_escalation = flag;
            }
            other => {
                return Err(PolicyParseError::UnknownField {
                    package: String::from_str(pkg_name),
                    field: String::from_str(other),
                });
            }
        }
    }

    Ok(PackageCapPolicy {
        package_name: String::from_str(pkg_name),
        allowed,
        allow_transitive_escalation,
    })
}

/// Parses package capability policies from Cargo/Blaze manifest TOML metadata.
///
/// Supports both:
/// - `[package.metadata.blaze.capabilities]` (scoped to `[package].name`), and
/// - `[workspace.metadata.blaze.capabilities.<pkg>]` (workspace-wide per-package policies).
pub fn parse_package_cap_policies(
    manifest_toml: &str,
) -> Result<Vec<PackageCapPolicy>, PolicyParseError>
using alloc: Alloc<'_>
{
    let cap = alloc;
    let parsed = Document::with_parsed(manifest_toml, Limits::SHIPPED, cap, |doc| {
        let root = doc.root();
        let mut out = LinearGuard::new(Vec::<PackageCapPolicy>::new(), |v| {
            v.drop_with_alloc_elems(cap);
        });

        if let Some(pkg_tbl) = root.get("package")
            && let Some(meta) = pkg_tbl.get("metadata")
            && let Some(blaze) = meta.get("blaze")
            && let Some(caps) = blaze.get("capabilities")
        {
            let Some(name_item) = pkg_tbl.get("name") else {
                return Err(PolicyParseError::MissingPackageName);
            };
            let Some(pkg_name) = name_item.as_str() else {
                return Err(PolicyParseError::MissingPackageName);
            };
            let policy = with alloc = cap { parse_policy_table(pkg_name, caps) }?;
            with alloc = cap {
                out.push(policy);
            }
        }

        if let Some(ws_tbl) = root.get("workspace")
            && let Some(meta) = ws_tbl.get("metadata")
            && let Some(blaze) = meta.get("blaze")
            && let Some(caps_tbl) = blaze.get("capabilities")
        {
            if !caps_tbl.is_table() {
                return Err(with alloc = cap {
                    PolicyParseError::InvalidType {
                        package: String::from_str("workspace"),
                        field: String::from_str("capabilities"),
                    }
                });
            }
            for pkg_entry in caps_tbl.children() {
                let pkg_name = pkg_entry.key();
                for existing in out.as_slice() {
                    if existing.package_name.as_str() == pkg_name {
                        return Err(with alloc = cap {
                            PolicyParseError::DuplicatePackage {
                                package: String::from_str(pkg_name),
                            }
                        });
                    }
                }
                let policy = with alloc = cap { parse_policy_table(pkg_name, pkg_entry) }?;
                with alloc = cap {
                    out.push(policy);
                }
            }
        }

        Ok(LinearGuard::dismiss(out))
    });

    match parsed {
        Ok(inner) => inner,
        Err(_) => Err(PolicyParseError::InvalidToml),
    }
}

/// Convenience helper for parsing a single `[package.metadata.blaze.capabilities]` manifest.
pub fn parse_package_cap_policy(
    manifest_toml: &str,
) -> Result<Option<PackageCapPolicy>, PolicyParseError>
using alloc: Alloc<'_>
{
    let cap = alloc;
    let policies = parse_package_cap_policies(manifest_toml)?;
    let mut guard = LinearGuard::new(policies, |v| v.drop_with_alloc_elems(cap));
    if guard.is_empty() {
        return Ok(None);
    }
    if guard.len() > 1 {
        let dup_name = String::from_str(guard.as_slice()[1].package_name.as_str());
        return Err(PolicyParseError::DuplicatePackage { package: dup_name });
    }
    let first = guard.pop();
    Ok(first)
}

fn find_policy<'a>(policies: &'a [PackageCapPolicy], pkg_name: &str) -> Option<&'a PackageCapPolicy> {
    policies.iter().find(|p| p.package_name.as_str() == pkg_name)
}

fn find_observed_idx(observed: &[ObservedPackageCaps], pkg_name: &str) -> Option<usize> {
    observed.iter().position(|o| o.package_name.as_str() == pkg_name)
}

fn hash_u32(hasher: &mut blaze_blake3::Hasher, n: u32) {
    hasher.update(&n.to_le_bytes());
}

fn hash_str(hasher: &mut blaze_blake3::Hasher, s: &str) {
    let len = u32::try_from(s.len()).expect("string length fits u32");
    hash_u32(hasher, len);
    hasher.update(s.as_bytes());
}

/// Verifies every package's direct AND transitive capability uses against `policies`.
///
/// - Any observed package not present in `policies` is governed by fail-closed defaults:
///   `allowed = CapMask::PURE`, `allow_transitive_escalation = false`.
/// - Every direct use outside `allowed` produces a [`CapViolation`] with
///   [`ViolationKind::Direct`].
/// - Whenever `allow_transitive_escalation == false`, the entire transitive dependency closure
///   is traversed (cycle-safe) and every reachable use outside `allowed` produces a
///   [`CapViolation`] with [`ViolationKind::Transitive`].
/// - Duplicate package entries or dangling dependency names fail loudly.
/// - Returns a sealed [`CapSandboxProof`] if and only if zero violations occur.
pub fn verify_capability_sandbox(
    policies: &[PackageCapPolicy],
    observed: &[ObservedPackageCaps],
) -> Result<CapSandboxProof, Vec<CapViolation>>
using alloc: Alloc<'_>
{
    let cap = alloc;
    let mut violations = LinearGuard::new(Vec::<CapViolation>::new(), |v| {
        v.drop_with_alloc_elems(cap);
    });

    // 1. Reject duplicate policies.
    for i in 0..policies.len() {
        for j in (i + 1)..policies.len() {
            if policies[i].package_name.as_str() == policies[j].package_name.as_str() {
                violations.push(CapViolation {
                    package: String::from_str(policies[j].package_name.as_str()),
                    fn_path: String::from_str("<manifest:duplicate-policy>"),
                    cap: CapKind::Unsafe,
                    def_hash: [0u8; 32],
                    kind: ViolationKind::DuplicatePolicy,
                });
            }
        }
    }

    // 2. Reject duplicate observed packages.
    for i in 0..observed.len() {
        for j in (i + 1)..observed.len() {
            if observed[i].package_name.as_str() == observed[j].package_name.as_str() {
                violations.push(CapViolation {
                    package: String::from_str(observed[j].package_name.as_str()),
                    fn_path: String::from_str("<graph:duplicate-package>"),
                    cap: CapKind::Unsafe,
                    def_hash: [0u8; 32],
                    kind: ViolationKind::DuplicateObservedPackage,
                });
            }
        }
    }

    // 3. Check direct uses, dependency completeness, and transitive escalations.
    let mut total_use_sites: u32 = 0;
    let mut workspace_caps = CapMask::PURE;

    let mut visited = LinearGuard::new(Vec::<bool>::new(), |v| v.drop_with(cap));
    let mut queue = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(cap));

    for (pkg_idx, pkg) in observed.iter().enumerate() {
        let (allowed, allow_transitive_escalation) = match find_policy(policies, pkg.package_name.as_str()) {
            Some(policy) => (policy.allowed, policy.allow_transitive_escalation),
            None => (CapMask::PURE, false),
        };

        // Direct capability uses.
        for site in pkg.direct_uses.as_slice() {
            total_use_sites = total_use_sites.saturating_add(1);
            workspace_caps = workspace_caps.with(site.cap);
            if !allowed.contains(site.cap) {
                violations.push(CapViolation {
                    package: String::from_str(pkg.package_name.as_str()),
                    fn_path: String::from_str(site.fn_path.as_str()),
                    cap: site.cap,
                    def_hash: site.def_hash,
                    kind: ViolationKind::Direct,
                });
            }
        }

        // Verify all declared direct dependencies exist in `observed`.
        for dep_name in pkg.dep_names.as_slice() {
            if find_observed_idx(observed, dep_name.as_str()).is_none() {
                violations.push(CapViolation {
                    package: String::from_str(pkg.package_name.as_str()),
                    fn_path: String::from_str("<graph:missing-dependency>"),
                    cap: CapKind::Unsafe,
                    def_hash: [0u8; 32],
                    kind: ViolationKind::MissingDependency {
                        missing_dep: String::from_str(dep_name.as_str()),
                    },
                });
            }
        }

        // Transitive capability escalation check (BFS across full dependency closure).
        if !allow_transitive_escalation {
            visited.clear();
            for _ in 0..observed.len() {
                visited.push(false);
            }
            queue.clear();
            visited.as_mut_slice()[pkg_idx] = true;

            for dep_name in pkg.dep_names.as_slice() {
                if let Some(dep_idx) = find_observed_idx(observed, dep_name.as_str())
                    && !visited.as_slice()[dep_idx]
                {
                    visited.as_mut_slice()[dep_idx] = true;
                    queue.push(dep_idx);
                }
            }

            let mut head = 0usize;
            while head < queue.len() {
                let cur_idx = queue.as_slice()[head];
                head += 1;
                let dep_pkg = &observed[cur_idx];

                for site in dep_pkg.direct_uses.as_slice() {
                    if !allowed.contains(site.cap) {
                        violations.push(CapViolation {
                            package: String::from_str(pkg.package_name.as_str()),
                            fn_path: String::from_str(site.fn_path.as_str()),
                            cap: site.cap,
                            def_hash: site.def_hash,
                            kind: ViolationKind::Transitive {
                                via_package: String::from_str(dep_pkg.package_name.as_str()),
                            },
                        });
                    }
                }

                for next_dep in dep_pkg.dep_names.as_slice() {
                    if let Some(next_idx) = find_observed_idx(observed, next_dep.as_str())
                        && !visited.as_slice()[next_idx]
                    {
                        visited.as_mut_slice()[next_idx] = true;
                        queue.push(next_idx);
                    }
                }
            }
        }
    }

    if !violations.is_empty() {
        return Err(LinearGuard::dismiss(violations));
    }

    // 4. Compute canonical order-independent BLAKE3 proof digest.
    let mut pol_order = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(cap));
    for i in 0..policies.len() {
        pol_order.push(i);
    }
    pol_order
        .as_mut_slice()
        .sort_by(|&a, &b| policies[a].package_name.as_str().cmp(policies[b].package_name.as_str()));

    let mut obs_order = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(cap));
    for i in 0..observed.len() {
        obs_order.push(i);
    }
    obs_order
        .as_mut_slice()
        .sort_by(|&a, &b| observed[a].package_name.as_str().cmp(observed[b].package_name.as_str()));

    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(CAP_SANDBOX_PROOF_DOMAIN);
    hash_u32(&mut hasher, u32::try_from(pol_order.len()).expect("policy count fits u32"));
    for &idx in pol_order.as_slice() {
        let p = &policies[idx];
        hash_str(&mut hasher, p.package_name.as_str());
        hasher.update(&p.allowed.bits().to_le_bytes());
        hasher.update(&[u8::from(p.allow_transitive_escalation)]);
    }

    hash_u32(&mut hasher, u32::try_from(obs_order.len()).expect("observed count fits u32"));
    let mut site_order = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(cap));
    let mut dep_order = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(cap));
    for &idx in obs_order.as_slice() {
        let o = &observed[idx];
        hash_str(&mut hasher, o.package_name.as_str());

        site_order.clear();
        for s_i in 0..o.direct_uses.len() {
            site_order.push(s_i);
        }
        let sites = o.direct_uses.as_slice();
        site_order.as_mut_slice().sort_by(|&a, &b| {
            sites[a]
                .fn_path
                .as_str()
                .cmp(sites[b].fn_path.as_str())
                .then_with(|| sites[a].cap.cmp(&sites[b].cap))
                .then_with(|| sites[a].def_hash.cmp(&sites[b].def_hash))
        });
        hash_u32(&mut hasher, u32::try_from(site_order.len()).expect("site count fits u32"));
        for &s_i in site_order.as_slice() {
            let site = &sites[s_i];
            hash_str(&mut hasher, site.fn_path.as_str());
            hasher.update(&site.cap.bit().to_le_bytes());
            hasher.update(&site.def_hash);
        }

        dep_order.clear();
        for d_i in 0..o.dep_names.len() {
            dep_order.push(d_i);
        }
        let deps = o.dep_names.as_slice();
        dep_order
            .as_mut_slice()
            .sort_by(|&a, &b| deps[a].as_str().cmp(deps[b].as_str()));
        hash_u32(&mut hasher, u32::try_from(dep_order.len()).expect("dep count fits u32"));
        for &d_i in dep_order.as_slice() {
            hash_str(&mut hasher, deps[d_i].as_str());
        }
    }

    Ok(CapSandboxProof {
        proof_digest: hasher.finalize(),
        verified_packages: u32::try_from(observed.len()).expect("observed count fits u32"),
        verified_use_sites: total_use_sites,
        workspace_caps,
        _sealed: (),
    })
}
