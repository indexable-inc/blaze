//! The statics D170 C3 and D173 allow, by crate and name: the foreign heap, the profile ring and
//! the signal handler, "each named and capped". The one table of them: `process-static` reads it
//! here (a driver gives each file the rows of its crate, [`statics_of_path`], in its
//! [`crate::Scope`]), and scripts/src/bin/ambient/sansio.rs reads this file's tokens for its
//! `statics` column (each `AllowedStatic { krate: "..", name: "..", .. }`), so a crate holding
//! one of the three can reach zero and a fourth static is refused by both. A row is added only
//! with the change that makes the static one of the three; the script refuses a row whose crate
//! does not declare that name exactly once outside test code.

/// Which of the three a static is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Allowed {
    /// The foreign heap (D173): Rust's `#[global_allocator]`, in the binary crate alone, for the
    /// third-party code compiled into the binary (the vendored cryptography, etc.), which
    /// allocates through Rust's hook. It goes when the last third-party package goes.
    ForeignHeap,
    /// The profile ring below bstd (end-state.md D170: "the trace ring below bstd stays the one
    /// static C3 allows").
    ProfileRing,
    /// The one word a signal handler can reach (a handler takes no argument).
    SignalHandler,
}

/// One allowed static: its crate (its directory under `crates/`), its name as declared (a
/// `static NAME` or a `thread_local!`'s `static NAME`), and which of the three it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AllowedStatic {
    pub krate: &'static str,
    pub name: &'static str,
    pub why: Allowed,
}

/// Every allowed static, sorted by crate then name. Read as tokens by the sansio script: keep
/// each row an `AllowedStatic { krate: "..", name: "..", why: .. }` with string literals.
pub const ALLOWED_STATICS: [AllowedStatic; 5] = [
    AllowedStatic { krate: "blaze-cli", name: "HEAP", why: Allowed::ForeignHeap },
    AllowedStatic { krate: "blaze-core", name: "ASKED", why: Allowed::SignalHandler },
    AllowedStatic { krate: "blaze-core", name: "HELD", why: Allowed::SignalHandler },
    AllowedStatic { krate: "blaze-core", name: "TERMINATE", why: Allowed::SignalHandler },
    AllowedStatic { krate: "blaze-trace", name: "PROFILE", why: Allowed::ProfileRing },
];

// The driver passes crate facts through Scope::statics. Bit 15 in Scope::key
// belongs to in_hermetic. Keep the owner flag disjoint from every static row.
pub(crate) const BLAZE_OWN: u16 = 1 << 14;
// Parent attributes and function context are absent from a child item's tokens.
pub(crate) const ALLOW_TRANSMUTE: u16 = 1 << 13;
pub(crate) const ALLOW_SYMBOL_STRIP: u16 = 1 << 12;
pub(crate) const SYMBOL_CONTEXT: u16 = 1 << 11;
pub(crate) const ALLOW_PARTIAL_SORT: u16 = 1 << 10;
pub(crate) const ALLOW_CAPACITY: u16 = 1 << 9;
pub(crate) const ALLOW_STAGE0: u16 = 1 << 8;
pub(crate) const ALLOW_UNORDERED: u16 = 1 << 7;
const _: () = assert!(ALLOWED_STATICS.len() <= 7, "the allowed statics fit Scope::statics");

/// Whether `path` (relative to the workspace's root) belongs to `bstd::procs::hermetic`, the one
/// module allowed to invoke the OS's `sandbox-exec` binary directly (`Rule::RawSandboxExec`).
pub fn is_hermetic_path(path: &str) -> bool {
    let rest = path
        .strip_prefix("crates/blaze-std/src/procs/")
        .or_else(|| path.strip_prefix("crates/bstd/src/procs/"))
        .or_else(|| path.strip_prefix("bstd/src/procs/"));
    matches!(rest, Some("hermetic.rs")) || rest.is_some_and(|r| r.starts_with("hermetic/"))
}

/// Whether `path` (relative to the workspace's root) belongs to `crates/blaze-text/**` or
/// `crates/blaze-hex/**`, the canonical formatting/hex implementation crates exempt from
/// `Rule::FmtIdiom`.
pub fn is_fmt_impl_path(path: &str) -> bool {
    let Some(rest) = path.strip_prefix("crates/") else { return false };
    rest.starts_with("blaze-text/") || rest.starts_with("blaze-hex/")
}

/// Whether `path` (relative to the workspace's root) belongs to `crates/blaze-format-core/**`,
/// the canonical wire-codec implementation crate exempt from `Rule::ManualWireCodec`.
pub fn is_format_core_path(path: &str) -> bool {
    let Some(rest) = path.strip_prefix("crates/") else { return false };
    rest.starts_with("blaze-format-core/")
}

/// The allowed static rows and branded allocator ownership bit for a
/// workspace-relative file, packed for [`crate::Scope::statics`].
pub fn statics_of_path(path: &str) -> u16 {
    let Some(rest) = path.strip_prefix("crates/").or_else(|| path.strip_prefix("crates\\")) else {
        return 0;
    };
    let in_crate = |name: &str| {
        rest.strip_prefix(name).is_some_and(|after| after.starts_with('/') || after.starts_with('\\'))
    };
    let mut mask = if in_crate("blaze-own") { BLAZE_OWN } else { 0 };
    for (at, row) in ALLOWED_STATICS.iter().enumerate() {
        if in_crate(row.krate) {
            mask |= 1 << at;
        }
    }
    mask
}

/// Whether a static named `name` is one of the rows `mask` gives.
pub(crate) fn allows(mask: u16, name: &str) -> bool {
    ALLOWED_STATICS.iter().enumerate().any(|(at, row)| mask & (1 << at) != 0 && row.name == name)
}
