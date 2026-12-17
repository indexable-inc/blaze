//! Built-in ecosystem patches and their compatibility windows.

#![forbid(unsafe_code)]

pub(crate) mod async_trait;
pub mod build_scripts;
#[cfg(feature = "runtime")]
pub mod inproc_eval;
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

// These attribute patches render their input as text. A nested macro can
// observe its original span (line!, column!, or a user macro forwarding to
// either), which the re-lexed wrapper no longer has.
fn check_attribute_spans(stream: &blaze_expand::TokenStream<'_>) -> Result<(), crate::comptime_patch::Declined> {
    use crate::comptime_patch::{Declined, is_any_ident, is_punct};
    for at in 1..stream.len() {
        if is_punct(stream, at, '!') && is_any_ident(stream, at - 1)
            && matches!(stream.tokens().get(at + 1).map(|token| token.kind), Some(blaze_expand::TokenKind::Open(_)))
        {
            return Err(Declined::HygieneSensitive);
        }
    }
    Ok(())
}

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
        parse_version(version).map_or(false, |(major, minor, patch)| {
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

const fn entry(
    kind: PatchKind,
    crate_name: &'static str,
    aliases: &'static [&'static str],
    major: u32,
    (min_minor, min_patch): (u32, u32),
    (max_minor, max_patch): (u32, Option<u32>),
    items_or_cfgs: &'static [&'static str],
) -> PatchEntry {
    PatchEntry {
        kind, crate_name, aliases, items_or_cfgs,
        semver: SemverRange { major, min_minor, min_patch, max_minor, max_patch },
    }
}

// Rows give a major version and inclusive (minor, patch) bounds in SemverRange::matches order.
pub const PATCH_REGISTRY: &[PatchEntry] = &[
    entry(PatchKind::ProcMacro, "multiversion_no_op", &[], 1, (0, 0), (0, Some(0)), &["multiversion"]),
    entry(PatchKind::ProcMacro, "serde_derive", &[], 1, (0, 100), (0, Some(299)), &["Serialize", "Deserialize"]),
    entry(PatchKind::ProcMacro, "thiserror-impl", &[], 1, (0, 0), (0, Some(99)), &["Error"]),
    entry(PatchKind::ProcMacro, "thiserror-impl", &[], 2, (0, 0), (0, Some(99)), &["Error"]),
    entry(PatchKind::ProcMacro, "bytemuck_derive", &[], 1, (0, 0), (99, Some(99)), &["Zeroable", "Pod", "NoUninit", "AnyBitPattern", "TransparentWrapper"]),
    entry(PatchKind::ProcMacro, "paste", &[], 1, (0, 0), (0, Some(99)), &["paste"]),
    entry(PatchKind::ProcMacro, "tokio-macros", &[], 2, (0, 0), (9, Some(99)), &["main", "test", "main_rt", "test_rt"]),
    entry(PatchKind::ProcMacro, "clap_derive", &[], 4, (4, 0), (9, Some(99)), &["ValueEnum", "Parser", "Subcommand", "Args"]),
    entry(PatchKind::ProcMacro, "clap_derive", &[], 4, (0, 0), (3, None), &["ValueEnum"]),
    entry(PatchKind::ProcMacro, "strum_macros", &[], 0, (26, 0), (28, Some(99)), &["AsRefStr", "IntoStaticStr", "EnumCount", "Display", "EnumString", "EnumIter", "VariantNames", "FromRepr"]),
    entry(PatchKind::ProcMacro, "derive_more", &["derive_more-impl"], 1, (0, 0), (u32::MAX, None), &["From", "Into", "Deref", "DerefMut", "AsRef", "AsMut", "Constructor", "Display", "IsVariant", "Add", "Sub"]),
    entry(PatchKind::ProcMacro, "derive_more", &["derive_more-impl"], 2, (0, 0), (9, Some(99)), &["From", "Into", "Deref", "DerefMut", "AsRef", "AsMut", "Constructor", "Display", "IsVariant", "Add", "Sub"]),
    entry(PatchKind::ProcMacro, "zerocopy-derive", &[], 0, (8, 0), (8, Some(66)), &["FromBytes", "IntoBytes", "Immutable", "KnownLayout", "Unaligned"]),
    entry(PatchKind::ProcMacro, "num_enum_derive", &[], 0, (7, 0), (7, Some(99)), &["TryFromPrimitive", "IntoPrimitive", "FromPrimitive"]),
    entry(PatchKind::ProcMacro, "tracing-attributes", &[], 0, (1, 20), (1, Some(99)), &["instrument"]),
    entry(PatchKind::ProcMacro, "async-trait", &[], 0, (1, 50), (1, Some(99)), &["async_trait"]),
    entry(PatchKind::ProcMacro, "pin-project-internal", &[], 1, (1, 0), (1, Some(13)), &["pin_project"]),
    entry(PatchKind::BuildScript, "crossbeam-deque", &[], 0, (8, 8), (8, Some(8)), &["crossbeam_sanitize_thread"]),
    entry(PatchKind::BuildScript, "crossbeam-epoch", &[], 0, (9, 21), (9, Some(21)), &["crossbeam_sanitize_thread"]),
    entry(PatchKind::BuildScript, "zmij", &[], 1, (0, 23), (0, Some(23)), &["exhaustive", "opt_level", "zmij_no_select_unpredictable"]),
    entry(PatchKind::BuildScript, "encoding_rs", &[], 0, (8, 44), (8, Some(44)), &["slow_mm_packus_epi16"]),
    entry(PatchKind::BuildScript, "libc", &[], 0, (2, 177), (2, Some(177)), build_scripts::LIBC_177_CFGS),
    entry(PatchKind::BuildScript, "libc", &[], 0, (2, 189), (2, Some(189)), build_scripts::LIBC_189_CFGS),
    entry(PatchKind::BuildScript, "libc", &[], 0, (2, 190), (2, Some(190)), build_scripts::LIBC_190_CFGS),
    entry(PatchKind::BuildScript, "libc", &[], 0, (2, 191), (2, Some(191)), build_scripts::LIBC_191_CFGS),
    entry(PatchKind::BuildScript, "serde", &[], 1, (0, 228), (0, Some(229)), build_scripts::SERDE_CFGS),
    entry(PatchKind::BuildScript, "serde_core", &[], 1, (0, 228), (0, Some(229)), build_scripts::SERDE_CORE_CFGS),
    entry(PatchKind::BuildScript, "serde_json", &[], 1, (0, 140), (0, Some(154)), build_scripts::SERDE_JSON_CFGS),
    entry(PatchKind::BuildScript, "anyhow", &[], 1, (0, 104), (0, Some(105)), build_scripts::ANYHOW_CFGS),
    entry(PatchKind::BuildScript, "thiserror", &[], 1, (0, 69), (0, Some(69)), build_scripts::THISERROR_1_CFGS),
    entry(PatchKind::BuildScript, "thiserror", &[], 2, (0, 18), (0, Some(21)), build_scripts::THISERROR_2_CFGS),
    entry(PatchKind::BuildScript, "proc-macro2", &[], 1, (0, 101), (0, Some(107)), build_scripts::PROC_MACRO2_CFGS),
    entry(PatchKind::BuildScript, "quote", &[], 1, (0, 41), (0, Some(47)), build_scripts::QUOTE_CFGS),
    entry(PatchKind::BuildScript, "semver", &[], 1, (0, 20), (0, Some(22)), NO_EMITTED_CFGS),
    entry(PatchKind::BuildScript, "semver", &[], 1, (0, 23), (0, Some(23)), build_scripts::SEMVER_23_CFGS),
    entry(PatchKind::BuildScript, "semver", &[], 1, (0, 24), (0, Some(26)), build_scripts::SEMVER_CFGS),
    entry(PatchKind::BuildScript, "parking_lot_core", &[], 0, (9, 11), (9, Some(12)), build_scripts::PARKING_LOT_CORE_CFGS),
    entry(PatchKind::BuildScript, "crossbeam-utils", &[], 0, (8, 21), (8, Some(21)), build_scripts::CROSSBEAM_UTILS_CFGS),
    entry(PatchKind::BuildScript, "crossbeam-utils", &[], 0, (8, 23), (8, Some(23)), build_scripts::CROSSBEAM_UTILS_CFGS),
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

/// Eligibility for generic consumer scans. Identity expansion also needs
/// proof of the macro package itself, which a consumer scan cannot provide.
pub fn supports_proc_macro_version(crate_name: &str, version: &str) -> bool {
    !crate::comptime_patch::is_identity_macro(crate_name)
        && proc_macro_version_entry(crate_name, version).is_some()
}

pub(crate) fn proc_macro_version_entry(crate_name: &str, version: &str) -> Option<&'static PatchEntry> {
    PATCH_REGISTRY.iter().find(|entry| {
        entry.kind == PatchKind::ProcMacro && entry.matches_name(crate_name) && entry.semver.matches(version)
    })
}

pub fn is_registered_build_script(crate_name: &str) -> bool {
    registry_entry(PatchKind::BuildScript, crate_name).is_some()
}
