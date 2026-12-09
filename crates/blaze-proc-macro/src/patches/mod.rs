//! Built-in ecosystem patches and their compatibility windows.

#![forbid(unsafe_code)]

pub(crate) mod async_trait;
pub mod build_scripts;
pub(crate) mod clap_derive;
pub(crate) mod derive_more;
pub(crate) mod num_enum_derive;
pub(crate) mod pin_project;
pub(crate) mod strum_macros;
pub(crate) mod tokio_macros;
pub(crate) mod tracing_attrs;
pub(crate) mod zerocopy_derive;

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PatchKind {
    ProcMacro,
    BuildScript,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SemverRange {
    pub major: u32,
    pub min_minor: u32,
    pub max_minor: u32,
    pub min_patch: u32,
    pub max_patch: Option<u32>,
}

impl SemverRange {
    pub fn matches(&self, version: &str) -> bool {
        parse_version(version).is_some_and(|(major, minor, patch)| {
            major == self.major
                && (minor, patch) >= (self.min_minor, self.min_patch)
                && (minor, patch) <= (self.max_minor, self.max_patch.unwrap_or(u32::MAX))
        })
    }
}

fn parse_version(version: &str) -> Option<(u32, u32, u32)> {
    fn number(component: &str) -> Option<u32> {
        if component.is_empty()
            || (component.len() > 1 && component.starts_with('0'))
            || !component.bytes().all(|byte| byte.is_ascii_digit())
        {
            return None;
        }
        component.parse().ok()
    }

    let (major, rest) = version.split_once('.')?;
    let (minor, patch) = rest.split_once('.')?;
    Some((number(major)?, number(minor)?, number(patch)?))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PatchEntry {
    pub kind: PatchKind,
    pub crate_name: &'static str,
    pub aliases: &'static [&'static str],
    pub semver: SemverRange,
    /// Macro names, declared cfgs, or a marker for scripts with no compiler-facing output.
    pub items_or_cfgs: &'static [&'static str],
}

// Some covered script units have no compiler-facing output. Keep that fact visible in the registry.
const NO_EMITTED_CFGS: &[&str] = &["no cfgs emitted"];

// Separate rows describe releases with distinct build-script behavior or major versions.
pub const PATCH_REGISTRY: &[PatchEntry] = &[
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "serde_derive",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: 0, min_patch: 100, max_patch: Some(299) },
        items_or_cfgs: &["Serialize", "Deserialize"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "thiserror-impl",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: 0, min_patch: 0, max_patch: Some(99) },
        items_or_cfgs: &["Error"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "thiserror-impl",
        aliases: &[],
        semver: SemverRange { major: 2, min_minor: 0, max_minor: 0, min_patch: 0, max_patch: Some(99) },
        items_or_cfgs: &["Error"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "bytemuck_derive",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: 99, min_patch: 0, max_patch: Some(99) },
        items_or_cfgs: &["Zeroable", "Pod", "NoUninit", "AnyBitPattern", "TransparentWrapper"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "paste",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: 0, min_patch: 0, max_patch: Some(99) },
        items_or_cfgs: &["paste"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "tokio-macros",
        aliases: &[],
        semver: SemverRange { major: 2, min_minor: 0, max_minor: 9, min_patch: 0, max_patch: Some(99) },
        items_or_cfgs: &["main", "test", "main_rt", "test_rt"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "clap_derive",
        aliases: &[],
        semver: SemverRange { major: 4, min_minor: 4, max_minor: 9, min_patch: 0, max_patch: Some(99) },
        items_or_cfgs: &["ValueEnum", "Parser", "Subcommand", "Args"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "clap_derive",
        aliases: &[],
        semver: SemverRange { major: 4, min_minor: 0, max_minor: 3, min_patch: 0, max_patch: None },
        items_or_cfgs: &["ValueEnum"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "strum_macros",
        aliases: &[],
        semver: SemverRange { major: 0, min_minor: 26, max_minor: 28, min_patch: 0, max_patch: Some(99) },
        items_or_cfgs: &["AsRefStr", "IntoStaticStr", "EnumCount", "Display", "EnumString", "EnumIter", "VariantNames", "FromRepr"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "derive_more",
        aliases: &["derive_more-impl"],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: u32::MAX, min_patch: 0, max_patch: None },
        items_or_cfgs: &["From", "Into", "Deref", "DerefMut", "AsRef", "AsMut", "Constructor", "Display", "IsVariant", "Add", "Sub"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "derive_more",
        aliases: &["derive_more-impl"],
        semver: SemverRange { major: 2, min_minor: 0, max_minor: 9, min_patch: 0, max_patch: Some(99) },
        items_or_cfgs: &["From", "Into", "Deref", "DerefMut", "AsRef", "AsMut", "Constructor", "Display", "IsVariant", "Add", "Sub"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "zerocopy-derive",
        aliases: &[],
        semver: SemverRange { major: 0, min_minor: 8, max_minor: 8, min_patch: 0, max_patch: Some(66) },
        items_or_cfgs: &["FromBytes", "IntoBytes", "Immutable", "KnownLayout", "Unaligned"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "num_enum_derive",
        aliases: &[],
        semver: SemverRange { major: 0, min_minor: 7, max_minor: 7, min_patch: 0, max_patch: Some(99) },
        items_or_cfgs: &["TryFromPrimitive", "IntoPrimitive", "FromPrimitive"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "tracing-attributes",
        aliases: &[],
        semver: SemverRange { major: 0, min_minor: 1, max_minor: 1, min_patch: 20, max_patch: Some(99) },
        items_or_cfgs: &["instrument"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "async-trait",
        aliases: &[],
        semver: SemverRange { major: 0, min_minor: 1, max_minor: 1, min_patch: 50, max_patch: Some(99) },
        items_or_cfgs: &["async_trait"],
    },
    PatchEntry {
        kind: PatchKind::ProcMacro,
        crate_name: "pin-project-internal",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 1, max_minor: 1, min_patch: 0, max_patch: Some(13) },
        items_or_cfgs: &["pin_project"],
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "libc",
        aliases: &[],
        semver: SemverRange { major: 0, min_minor: 2, max_minor: 2, min_patch: 177, max_patch: Some(177) },
        items_or_cfgs: build_scripts::LIBC_177_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "libc",
        aliases: &[],
        semver: SemverRange { major: 0, min_minor: 2, max_minor: 2, min_patch: 189, max_patch: Some(189) },
        items_or_cfgs: build_scripts::LIBC_189_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "libc",
        aliases: &[],
        semver: SemverRange { major: 0, min_minor: 2, max_minor: 2, min_patch: 190, max_patch: Some(190) },
        items_or_cfgs: build_scripts::LIBC_190_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "libc",
        aliases: &[],
        semver: SemverRange { major: 0, min_minor: 2, max_minor: 2, min_patch: 191, max_patch: Some(191) },
        items_or_cfgs: build_scripts::LIBC_191_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "serde",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: 0, min_patch: 228, max_patch: Some(229) },
        items_or_cfgs: build_scripts::SERDE_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "serde_core",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: 0, min_patch: 228, max_patch: Some(229) },
        items_or_cfgs: build_scripts::SERDE_CORE_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "serde_json",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: 0, min_patch: 140, max_patch: Some(154) },
        items_or_cfgs: build_scripts::SERDE_JSON_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "anyhow",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: 0, min_patch: 104, max_patch: Some(105) },
        items_or_cfgs: build_scripts::ANYHOW_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "thiserror",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: 0, min_patch: 69, max_patch: Some(69) },
        items_or_cfgs: build_scripts::THISERROR_1_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "thiserror",
        aliases: &[],
        semver: SemverRange { major: 2, min_minor: 0, max_minor: 0, min_patch: 18, max_patch: Some(21) },
        items_or_cfgs: build_scripts::THISERROR_2_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "proc-macro2",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: 0, min_patch: 101, max_patch: Some(107) },
        items_or_cfgs: build_scripts::PROC_MACRO2_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "quote",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: 0, min_patch: 41, max_patch: Some(47) },
        items_or_cfgs: build_scripts::QUOTE_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "semver",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: 0, min_patch: 20, max_patch: Some(22) },
        items_or_cfgs: NO_EMITTED_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "semver",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: 0, min_patch: 23, max_patch: Some(23) },
        items_or_cfgs: build_scripts::SEMVER_23_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "semver",
        aliases: &[],
        semver: SemverRange { major: 1, min_minor: 0, max_minor: 0, min_patch: 24, max_patch: Some(26) },
        items_or_cfgs: build_scripts::SEMVER_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "parking_lot_core",
        aliases: &[],
        semver: SemverRange { major: 0, min_minor: 9, max_minor: 9, min_patch: 11, max_patch: Some(12) },
        items_or_cfgs: build_scripts::PARKING_LOT_CORE_CFGS,
    },
    PatchEntry {
        kind: PatchKind::BuildScript,
        crate_name: "crossbeam-utils",
        aliases: &[],
        semver: SemverRange { major: 0, min_minor: 8, max_minor: 8, min_patch: 21, max_patch: Some(21) },
        items_or_cfgs: build_scripts::CROSSBEAM_UTILS_CFGS,
    },
];

impl PatchEntry {
    fn matches_name(&self, crate_name: &str) -> bool {
        fn equivalent(left: &str, right: &str) -> bool {
            left.len() == right.len()
                && left.bytes().zip(right.bytes()).all(|(left, right)| {
                    left == right || matches!((left, right), (b'_', b'-') | (b'-', b'_'))
                })
        }
        equivalent(self.crate_name, crate_name)
            || self.aliases.iter().any(|alias| equivalent(alias, crate_name))
    }
}

/// The first registry row for a crate. A patch with multiple version rows checks each row.
pub fn registry_entry(kind: PatchKind, crate_name: &str) -> Option<&'static PatchEntry> {
    PATCH_REGISTRY.iter().find(|entry| entry.kind == kind && entry.matches_name(crate_name))
}

pub fn supports_proc_macro_version(crate_name: &str, version: &str) -> bool {
    proc_macro_version_entry(crate_name, version).is_some()
}

pub(crate) fn proc_macro_version_entry(crate_name: &str, version: &str) -> Option<&'static PatchEntry> {
    PATCH_REGISTRY.iter().find(|entry| {
        entry.kind == PatchKind::ProcMacro && entry.matches_name(crate_name) && entry.semver.matches(version)
    })
}

pub fn is_registered_build_script(crate_name: &str) -> bool {
    registry_entry(PatchKind::BuildScript, crate_name).is_some()
}
