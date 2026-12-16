//! Capability-Pinned `Blaze.lock` Anti-Escalation Verifier.
//!
//! Pins every locked dependency's `(crate_name, version, blake3_tree_hash, granted_caps,
//! unsafe_digest)` in a deterministic canonical binary lock format (`BZCLK01`) and enforces
//! monotonic non-escalation on every lockfile transition via [`verify_lock_transition`].
//!
//! Any dependency update that silently gains ANY new [`CapMask`] bit (`net`, `fs`, `env`, `proc`,
//! `clock`, `unsafe`, `ffi`) or introduces/mutates an `unsafe_digest` without an exact
//! content-pinned [`CapEscalationApproval`] fails closed with a typed [`CapEscalationError`]
//! naming the exact crate and newly requested capability.

#![blaze::sans_io]

use core::cmp::Ordering;
use core::fmt;

use bstd::brand::LinearGuard;
use bstd::cap::{Alloc, DropWith, String, Vec};

use crate::pkg_caps::CapMask;
use crate::signing::ct_eq_32;

/// Magic prefix for Blaze canonical capability-pinned lock records (`BZCLK01`).
pub const CAP_LOCK_MAGIC: [u8; 7] = *b"BZCLK01";
/// Current canonical capability lock wire format version.
pub const CAP_LOCK_VERSION: u8 = 1;
/// Hard upper bound on serialized capability lock bytes decoded/encoded (16 MiB).
pub const MAX_CAP_LOCK_BYTES: usize = 16 * 1024 * 1024;
/// Hard upper bound on entries in one capability lockfile.
pub const MAX_CAP_LOCK_ENTRIES: u32 = 65_536;
/// Domain separator for [`CapLockDiff::transition_digest`].
pub const CAP_LOCK_PROOF_DOMAIN: &[u8] = b"blaze-cap-lock-transition-v1\0";

/// One capability-pinned dependency entry recorded in `Blaze.lock`.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct CapLockEntry {
    pub crate_name: String,
    pub version: String,
    pub blake3_tree_hash: [u8; 32],
    pub granted_caps: CapMask,
    pub unsafe_digest: Option<[u8; 32]>,
}

impl fmt::Debug for CapLockEntry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CapLockEntry")
            .field("crate_name", &self.crate_name.as_str())
            .field("version", &self.version.as_str())
            .field("blake3_tree_hash", &self.blake3_tree_hash)
            .field("granted_caps", &self.granted_caps)
            .field("unsafe_digest", &self.unsafe_digest)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for CapLockEntry {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self {
            crate_name,
            version,
            blake3_tree_hash: _,
            granted_caps: _,
            unsafe_digest: _,
        } = self;
        crate_name.drop_with(alloc);
        version.drop_with(alloc);
    }
}

/// Explicit, content-pinned approval authorizing a specific crate version + source tree to gain
/// capabilities or introduce/modify an `unsafe_digest`.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct CapEscalationApproval {
    pub crate_name: String,
    pub new_version: String,
    pub new_blake3_tree_hash: [u8; 32],
    pub approved_caps: CapMask,
    pub approved_unsafe_digest: Option<[u8; 32]>,
}

impl fmt::Debug for CapEscalationApproval {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CapEscalationApproval")
            .field("crate_name", &self.crate_name.as_str())
            .field("new_version", &self.new_version.as_str())
            .field("new_blake3_tree_hash", &self.new_blake3_tree_hash)
            .field("approved_caps", &self.approved_caps)
            .field("approved_unsafe_digest", &self.approved_unsafe_digest)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for CapEscalationApproval {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self {
            crate_name,
            new_version,
            new_blake3_tree_hash: _,
            approved_caps: _,
            approved_unsafe_digest: _,
        } = self;
        crate_name.drop_with(alloc);
        new_version.drop_with(alloc);
    }
}

/// Newly added dependency recorded in a verified [`CapLockDiff`].
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct CapLockAdded {
    pub crate_name: String,
    pub version: String,
    pub blake3_tree_hash: [u8; 32],
    pub granted_caps: CapMask,
    pub unsafe_digest: Option<[u8; 32]>,
}

impl fmt::Debug for CapLockAdded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CapLockAdded")
            .field("crate_name", &self.crate_name.as_str())
            .field("version", &self.version.as_str())
            .field("blake3_tree_hash", &self.blake3_tree_hash)
            .field("granted_caps", &self.granted_caps)
            .field("unsafe_digest", &self.unsafe_digest)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for CapLockAdded {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self {
            crate_name,
            version,
            blake3_tree_hash: _,
            granted_caps: _,
            unsafe_digest: _,
        } = self;
        crate_name.drop_with(alloc);
        version.drop_with(alloc);
    }
}

/// Updated dependency recorded in a verified [`CapLockDiff`].
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct CapLockUpdate {
    pub crate_name: String,
    pub old_version: String,
    pub new_version: String,
    pub old_tree_hash: [u8; 32],
    pub new_tree_hash: [u8; 32],
    pub old_caps: CapMask,
    pub new_caps: CapMask,
    pub dropped_caps: CapMask,
    pub unsafe_removed: bool,
}

impl fmt::Debug for CapLockUpdate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CapLockUpdate")
            .field("crate_name", &self.crate_name.as_str())
            .field("old_version", &self.old_version.as_str())
            .field("new_version", &self.new_version.as_str())
            .field("old_caps", &self.old_caps)
            .field("new_caps", &self.new_caps)
            .field("dropped_caps", &self.dropped_caps)
            .field("unsafe_removed", &self.unsafe_removed)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for CapLockUpdate {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self {
            crate_name,
            old_version,
            new_version,
            old_tree_hash: _,
            new_tree_hash: _,
            old_caps: _,
            new_caps: _,
            dropped_caps: _,
            unsafe_removed: _,
        } = self;
        crate_name.drop_with(alloc);
        old_version.drop_with(alloc);
        new_version.drop_with(alloc);
    }
}

/// Removed dependency recorded in a verified [`CapLockDiff`].
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct CapLockRemoved {
    pub crate_name: String,
    pub old_version: String,
    pub old_tree_hash: [u8; 32],
}

impl fmt::Debug for CapLockRemoved {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CapLockRemoved")
            .field("crate_name", &self.crate_name.as_str())
            .field("old_version", &self.old_version.as_str())
            .field("old_tree_hash", &self.old_tree_hash)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for CapLockRemoved {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { crate_name, old_version, old_tree_hash: _ } = self;
        crate_name.drop_with(alloc);
        old_version.drop_with(alloc);
    }
}

/// Verified non-escalating lockfile transition summary produced by [`verify_lock_transition`].
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct CapLockDiff {
    pub added: Vec<CapLockAdded>,
    pub updated: Vec<CapLockUpdate>,
    pub removed: Vec<CapLockRemoved>,
    pub unchanged_count: u32,
    pub transition_digest: [u8; 32],
}

impl fmt::Debug for CapLockDiff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CapLockDiff")
            .field("added", &self.added.as_slice())
            .field("updated", &self.updated.as_slice())
            .field("removed", &self.removed.as_slice())
            .field("unchanged_count", &self.unchanged_count)
            .field("transition_digest", &self.transition_digest)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for CapLockDiff {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { added, updated, removed, unchanged_count: _, transition_digest: _ } = self;
        added.drop_with_alloc_elems(alloc);
        updated.drop_with_alloc_elems(alloc);
        removed.drop_with_alloc_elems(alloc);
    }
}

/// Typed anti-escalation failure naming the exact crate and unauthorized capability or `unsafe`
/// change detected during [`verify_lock_transition`].
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub enum CapEscalationError {
    /// Lockfile contained more than one entry for the same `crate_name`.
    DuplicateCrate { crate_name: String, in_new_lock: bool },
    /// Lockfile entry carried unknown/reserved bits in `granted_caps`.
    InvalidCapMask { crate_name: String, raw_bits: u16 },
    /// Dependency update gained one or more new capability bits without explicit approval.
    CapabilityEscalated {
        crate_name: String,
        old_version: String,
        new_version: String,
        old_caps: CapMask,
        new_caps: CapMask,
        gained_caps: CapMask,
    },
    /// Dependency previously had no `unsafe` blocks (`None`) and now introduces `Some(digest)`.
    UnsafeAdded {
        crate_name: String,
        old_version: String,
        new_version: String,
        new_unsafe_digest: [u8; 32],
    },
    /// Dependency mutated its `unsafe_digest` without explicit approval.
    UnsafeDigestChanged {
        crate_name: String,
        old_version: String,
        new_version: String,
        old_unsafe_digest: [u8; 32],
        new_unsafe_digest: [u8; 32],
    },
    /// Newly added dependency requests non-`PURE` capabilities without explicit approval.
    NewCrateWithCapabilities { crate_name: String, version: String, granted_caps: CapMask },
    /// Newly added dependency contains `unsafe` code (`Some(digest)`) without explicit approval.
    NewCrateWithUnsafe { crate_name: String, version: String, unsafe_digest: [u8; 32] },
}

impl fmt::Debug for CapEscalationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CapEscalationError::DuplicateCrate { crate_name, in_new_lock } => f
                .debug_struct("DuplicateCrate")
                .field("crate_name", &crate_name.as_str())
                .field("in_new_lock", in_new_lock)
                .finish(),
            CapEscalationError::InvalidCapMask { crate_name, raw_bits } => f
                .debug_struct("InvalidCapMask")
                .field("crate_name", &crate_name.as_str())
                .field("raw_bits", raw_bits)
                .finish(),
            CapEscalationError::CapabilityEscalated {
                crate_name,
                old_version,
                new_version,
                old_caps,
                new_caps,
                gained_caps,
            } => f
                .debug_struct("CapabilityEscalated")
                .field("crate_name", &crate_name.as_str())
                .field("old_version", &old_version.as_str())
                .field("new_version", &new_version.as_str())
                .field("old_caps", old_caps)
                .field("new_caps", new_caps)
                .field("gained_caps", gained_caps)
                .finish(),
            CapEscalationError::UnsafeAdded {
                crate_name,
                old_version,
                new_version,
                new_unsafe_digest,
            } => f
                .debug_struct("UnsafeAdded")
                .field("crate_name", &crate_name.as_str())
                .field("old_version", &old_version.as_str())
                .field("new_version", &new_version.as_str())
                .field("new_unsafe_digest", new_unsafe_digest)
                .finish(),
            CapEscalationError::UnsafeDigestChanged {
                crate_name,
                old_version,
                new_version,
                old_unsafe_digest,
                new_unsafe_digest,
            } => f
                .debug_struct("UnsafeDigestChanged")
                .field("crate_name", &crate_name.as_str())
                .field("old_version", &old_version.as_str())
                .field("new_version", &new_version.as_str())
                .field("old_unsafe_digest", old_unsafe_digest)
                .field("new_unsafe_digest", new_unsafe_digest)
                .finish(),
            CapEscalationError::NewCrateWithCapabilities { crate_name, version, granted_caps } => f
                .debug_struct("NewCrateWithCapabilities")
                .field("crate_name", &crate_name.as_str())
                .field("version", &version.as_str())
                .field("granted_caps", granted_caps)
                .finish(),
            CapEscalationError::NewCrateWithUnsafe { crate_name, version, unsafe_digest } => f
                .debug_struct("NewCrateWithUnsafe")
                .field("crate_name", &crate_name.as_str())
                .field("version", &version.as_str())
                .field("unsafe_digest", unsafe_digest)
                .finish(),
        }
    }
}

impl fmt::Display for CapEscalationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CapEscalationError::DuplicateCrate { crate_name, in_new_lock } => write!(
                f,
                "duplicate lockfile entry for crate `{}` in {}",
                crate_name.as_str(),
                if *in_new_lock { "new_lock" } else { "old_lock" }
            ),
            CapEscalationError::InvalidCapMask { crate_name, raw_bits } => write!(
                f,
                "crate `{}` has invalid capability mask bits 0x{raw_bits:04x}",
                crate_name.as_str()
            ),
            CapEscalationError::CapabilityEscalated {
                crate_name,
                old_version,
                new_version,
                old_caps,
                new_caps,
                gained_caps,
            } => write!(
                f,
                "capability escalation in crate `{}` ({} -> {}): gained [{}] (was [{}], now [{}])",
                crate_name.as_str(),
                old_version.as_str(),
                new_version.as_str(),
                gained_caps,
                old_caps,
                new_caps,
            ),
            CapEscalationError::UnsafeAdded { crate_name, old_version, new_version, .. } => write!(
                f,
                "unapproved `unsafe` block introduced in crate `{}` ({} -> {})",
                crate_name.as_str(),
                old_version.as_str(),
                new_version.as_str(),
            ),
            CapEscalationError::UnsafeDigestChanged {
                crate_name,
                old_version,
                new_version,
                ..
            } => write!(
                f,
                "unapproved `unsafe_digest` change in crate `{}` ({} -> {})",
                crate_name.as_str(),
                old_version.as_str(),
                new_version.as_str(),
            ),
            CapEscalationError::NewCrateWithCapabilities { crate_name, version, granted_caps } => {
                write!(
                    f,
                    "new dependency `{}` ({}) requests unapproved capabilities [{}]",
                    crate_name.as_str(),
                    version.as_str(),
                    granted_caps,
                )
            }
            CapEscalationError::NewCrateWithUnsafe { crate_name, version, .. } => write!(
                f,
                "new dependency `{}` ({}) introduces unapproved `unsafe` code",
                crate_name.as_str(),
                version.as_str(),
            ),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for CapEscalationError {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            CapEscalationError::DuplicateCrate { crate_name, in_new_lock: _ }
            | CapEscalationError::InvalidCapMask { crate_name, raw_bits: _ } => {
                crate_name.drop_with(alloc);
            }
            CapEscalationError::CapabilityEscalated {
                crate_name,
                old_version,
                new_version,
                old_caps: _,
                new_caps: _,
                gained_caps: _,
            }
            | CapEscalationError::UnsafeAdded {
                crate_name,
                old_version,
                new_version,
                new_unsafe_digest: _,
            }
            | CapEscalationError::UnsafeDigestChanged {
                crate_name,
                old_version,
                new_version,
                old_unsafe_digest: _,
                new_unsafe_digest: _,
            } => {
                crate_name.drop_with(alloc);
                old_version.drop_with(alloc);
                new_version.drop_with(alloc);
            }
            CapEscalationError::NewCrateWithCapabilities {
                crate_name,
                version,
                granted_caps: _,
            }
            | CapEscalationError::NewCrateWithUnsafe { crate_name, version, unsafe_digest: _ } => {
                crate_name.drop_with(alloc);
                version.drop_with(alloc);
            }
        }
    }
}

/// Typed failure from canonical `BZCLK01` lockfile encoding or decoding.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CapLockCodecError {
    /// Entry count exceeded [`MAX_CAP_LOCK_ENTRIES`].
    TooManyEntries { count: usize },
    /// Serialized payload exceeded [`MAX_CAP_LOCK_BYTES`].
    PayloadTooLarge { len: usize, max: usize },
    /// Header did not start with [`CAP_LOCK_MAGIC`].
    InvalidMagic,
    /// Wire format version was not [`CAP_LOCK_VERSION`].
    UnsupportedVersion { version: u8 },
    /// Stream ended before the expected field completed.
    Truncated,
    /// String field was not valid UTF-8.
    InvalidUtf8,
    /// `granted_caps` carried unknown reserved bits.
    InvalidCapMask { entry_index: u32, raw_bits: u16 },
    /// `has_unsafe_digest` tag byte was neither `0` nor `1`.
    InvalidUnsafeTag { entry_index: u32, tag: u8 },
    /// Duplicate `crate_name` encountered during encoding or decoding.
    DuplicateCrate { entry_index: u32 },
    /// Decoded entries were not in strict ascending canonical `crate_name` order.
    NonCanonicalOrder { entry_index: u32 },
    /// Extra unconsumed bytes remained after the last entry.
    TrailingBytes { remaining: usize },
}

impl fmt::Display for CapLockCodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CapLockCodecError::TooManyEntries { count } => {
                write!(f, "capability lockfile has too many entries ({count})")
            }
            CapLockCodecError::PayloadTooLarge { len, max } => {
                write!(f, "capability lockfile payload too large ({len} > {max} bytes)")
            }
            CapLockCodecError::InvalidMagic => f.write_str("invalid capability lockfile magic"),
            CapLockCodecError::UnsupportedVersion { version } => {
                write!(f, "unsupported capability lockfile version {version}")
            }
            CapLockCodecError::Truncated => f.write_str("truncated capability lockfile"),
            CapLockCodecError::InvalidUtf8 => f.write_str("invalid UTF-8 in capability lockfile"),
            CapLockCodecError::InvalidCapMask { entry_index, raw_bits } => write!(
                f,
                "invalid capability mask 0x{raw_bits:04x} at lock entry {entry_index}"
            ),
            CapLockCodecError::InvalidUnsafeTag { entry_index, tag } => {
                write!(f, "invalid unsafe_digest tag {tag} at lock entry {entry_index}")
            }
            CapLockCodecError::DuplicateCrate { entry_index } => {
                write!(f, "duplicate crate_name at lock entry {entry_index}")
            }
            CapLockCodecError::NonCanonicalOrder { entry_index } => {
                write!(f, "non-canonical crate_name order at lock entry {entry_index}")
            }
            CapLockCodecError::TrailingBytes { remaining } => {
                write!(f, "{remaining} trailing bytes in capability lockfile")
            }
        }
    }
}

fn approval_matches_entry(approval: &CapEscalationApproval, entry: &CapLockEntry) -> bool {
    approval.crate_name.as_str() == entry.crate_name.as_str()
        && approval.new_version.as_str() == entry.version.as_str()
        && ct_eq_32(&approval.new_blake3_tree_hash, &entry.blake3_tree_hash)
        && CapMask::from_raw(approval.approved_caps.bits()).is_some()
}

fn has_cap_approval(
    approvals: &[CapEscalationApproval],
    entry: &CapLockEntry,
    needed_caps: CapMask,
) -> bool {
    approvals.iter().any(|a| approval_matches_entry(a, entry) && a.approved_caps.contains_mask(needed_caps))
}

fn has_unsafe_approval(
    approvals: &[CapEscalationApproval],
    entry: &CapLockEntry,
    needed_digest: [u8; 32],
) -> bool {
    approvals.iter().any(|a| {
        approval_matches_entry(a, entry)
            && a.approved_unsafe_digest.as_ref().is_some_and(|d| ct_eq_32(d, &needed_digest))
    })
}

fn hash_lock_entries(hasher: &mut blaze_blake3::Hasher, entries: &[CapLockEntry], order: &[usize]) {
    hasher.update(&u64::try_from(order.len()).expect("usize fits u64").to_le_bytes());
    for &idx in order {
        let e = &entries[idx];
        hasher.update(&u64::try_from(e.crate_name.len()).expect("usize fits u64").to_le_bytes());
        hasher.update(e.crate_name.as_bytes());
        hasher.update(&u64::try_from(e.version.len()).expect("usize fits u64").to_le_bytes());
        hasher.update(e.version.as_bytes());
        hasher.update(&e.blake3_tree_hash);
        hasher.update(&e.granted_caps.bits().to_le_bytes());
        match e.unsafe_digest {
            Some(digest) => {
                hasher.update(&[1u8]);
                hasher.update(&digest);
            }
            None => {
                hasher.update(&[0u8]);
            }
        }
    }
}

fn build_sorted_index(
    entries: &[CapLockEntry],
    in_new_lock: bool,
) -> Result<Vec<usize>, CapEscalationError>
using alloc: Alloc<'_>
{
    let cap = alloc;
    let mut order = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(cap));
    for i in 0..entries.len() {
        order.push(i);
    }
    order
        .as_mut_slice()
        .sort_unstable_by(|&a, &b| entries[a].crate_name.as_str().cmp(entries[b].crate_name.as_str()));

    let order_slice = order.as_slice();
    for (pos, &idx) in order_slice.iter().enumerate() {
        let e = &entries[idx];
        if CapMask::from_raw(e.granted_caps.bits()).is_none() {
            return Err(CapEscalationError::InvalidCapMask {
                crate_name: String::from_str(e.crate_name.as_str()),
                raw_bits: e.granted_caps.bits(),
            });
        }
        if pos > 0 {
            let prev = &entries[order_slice[pos - 1]];
            if prev.crate_name.as_str() == e.crate_name.as_str() {
                return Err(CapEscalationError::DuplicateCrate {
                    crate_name: String::from_str(e.crate_name.as_str()),
                    in_new_lock,
                });
            }
        }
    }
    Ok(LinearGuard::dismiss(order))
}

/// Verifies a lockfile transition `old_lock -> new_lock` with zero implicit escalation approvals.
///
/// Precondition: callers must derive each entry's `blake3_tree_hash`, `granted_caps`, and
/// `unsafe_digest` from the verified dependency source tree (never blindly trusting unverified
/// metadata supplied by an untrusted lockfile).
///
/// Fails loudly with a typed [`CapEscalationError`] naming the exact crate and newly requested
/// capability whenever:
/// - any existing dependency gains one or more [`CapMask`] bits,
/// - any existing dependency introduces `unsafe` code (`None -> Some(_)`) or changes its
///   `unsafe_digest` (`Some(a) -> Some(b)` with `a != b`),
/// - any newly added dependency requests non-`PURE` capabilities or contains `unsafe` code.
///
/// Clean patch/minor bumps with identical or strictly reduced capabilities and identical or removed
/// `unsafe_digest` succeed and return a deterministic [`CapLockDiff`].
pub fn verify_lock_transition(
    old_lock: &[CapLockEntry],
    new_lock: &[CapLockEntry],
) -> Result<CapLockDiff, CapEscalationError>
using alloc: Alloc<'_>
{
    verify_lock_transition_with_approvals(old_lock, new_lock, &[])
}

/// Verifies a lockfile transition `old_lock -> new_lock`, allowing only escalations or `unsafe`
/// changes explicitly pinned to `(crate_name, new_version, new_blake3_tree_hash)` in `approvals`.
///
/// Precondition: callers must derive each entry's `blake3_tree_hash`, `granted_caps`, and
/// `unsafe_digest` from the verified dependency source tree.
pub fn verify_lock_transition_with_approvals(
    old_lock: &[CapLockEntry],
    new_lock: &[CapLockEntry],
    approvals: &[CapEscalationApproval],
) -> Result<CapLockDiff, CapEscalationError>
using alloc: Alloc<'_>
{
    let cap = alloc;
    let old_order = LinearGuard::new(build_sorted_index(old_lock, false)?, |v| v.drop_with(cap));
    let new_order = LinearGuard::new(build_sorted_index(new_lock, true)?, |v| v.drop_with(cap));

    let mut added = LinearGuard::new(Vec::<CapLockAdded>::new(), |v| {
        v.drop_with_alloc_elems(cap);
    });
    let mut updated = LinearGuard::new(Vec::<CapLockUpdate>::new(), |v| {
        v.drop_with_alloc_elems(cap);
    });
    let mut removed = LinearGuard::new(Vec::<CapLockRemoved>::new(), |v| {
        v.drop_with_alloc_elems(cap);
    });
    let mut unchanged_count = 0u32;

    let old_idx = old_order.as_slice();
    let new_idx = new_order.as_slice();
    let mut i = 0usize;
    let mut j = 0usize;

    while i < old_idx.len() || j < new_idx.len() {
        let ord = match (i < old_idx.len(), j < new_idx.len()) {
            (true, true) => {
                old_lock[old_idx[i]].crate_name.as_str().cmp(new_lock[new_idx[j]].crate_name.as_str())
            }
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => break,
        };

        match ord {
            Ordering::Less => {
                let old_e = &old_lock[old_idx[i]];
                removed.push(CapLockRemoved {
                    crate_name: String::from_str(old_e.crate_name.as_str()),
                    old_version: String::from_str(old_e.version.as_str()),
                    old_tree_hash: old_e.blake3_tree_hash,
                });
                i += 1;
            }
            Ordering::Greater => {
                let new_e = &new_lock[new_idx[j]];
                if !new_e.granted_caps.is_pure()
                    && !has_cap_approval(approvals, new_e, new_e.granted_caps)
                {
                    return Err(CapEscalationError::NewCrateWithCapabilities {
                        crate_name: String::from_str(new_e.crate_name.as_str()),
                        version: String::from_str(new_e.version.as_str()),
                        granted_caps: new_e.granted_caps,
                    });
                }
                if let Some(digest) = new_e.unsafe_digest {
                    if !has_unsafe_approval(approvals, new_e, digest) {
                        return Err(CapEscalationError::NewCrateWithUnsafe {
                            crate_name: String::from_str(new_e.crate_name.as_str()),
                            version: String::from_str(new_e.version.as_str()),
                            unsafe_digest: digest,
                        });
                    }
                }
                added.push(CapLockAdded {
                    crate_name: String::from_str(new_e.crate_name.as_str()),
                    version: String::from_str(new_e.version.as_str()),
                    blake3_tree_hash: new_e.blake3_tree_hash,
                    granted_caps: new_e.granted_caps,
                    unsafe_digest: new_e.unsafe_digest,
                });
                j += 1;
            }
            Ordering::Equal => {
                let old_e = &old_lock[old_idx[i]];
                let new_e = &new_lock[new_idx[j]];

                let gained = new_e.granted_caps.difference(old_e.granted_caps);
                if !gained.is_pure() && !has_cap_approval(approvals, new_e, gained) {
                    return Err(CapEscalationError::CapabilityEscalated {
                        crate_name: String::from_str(new_e.crate_name.as_str()),
                        old_version: String::from_str(old_e.version.as_str()),
                        new_version: String::from_str(new_e.version.as_str()),
                        old_caps: old_e.granted_caps,
                        new_caps: new_e.granted_caps,
                        gained_caps: gained,
                    });
                }

                let same_digest = if let Some(new_digest) = new_e.unsafe_digest {
                    match old_e.unsafe_digest {
                        None => {
                            if !has_unsafe_approval(approvals, new_e, new_digest) {
                                return Err(CapEscalationError::UnsafeAdded {
                                    crate_name: String::from_str(new_e.crate_name.as_str()),
                                    old_version: String::from_str(old_e.version.as_str()),
                                    new_version: String::from_str(new_e.version.as_str()),
                                    new_unsafe_digest: new_digest,
                                });
                            }
                            false
                        }
                        Some(old_digest) if !ct_eq_32(&old_digest, &new_digest) => {
                            if !has_unsafe_approval(approvals, new_e, new_digest) {
                                return Err(CapEscalationError::UnsafeDigestChanged {
                                    crate_name: String::from_str(new_e.crate_name.as_str()),
                                    old_version: String::from_str(old_e.version.as_str()),
                                    new_version: String::from_str(new_e.version.as_str()),
                                    old_unsafe_digest: old_digest,
                                    new_unsafe_digest: new_digest,
                                });
                            }
                            false
                        }
                        Some(_) => true,
                    }
                } else {
                    old_e.unsafe_digest.is_none()
                };

                let identical = old_e.version.as_str() == new_e.version.as_str()
                    && ct_eq_32(&old_e.blake3_tree_hash, &new_e.blake3_tree_hash)
                    && old_e.granted_caps == new_e.granted_caps
                    && same_digest;
                if identical {
                    unchanged_count = unchanged_count.checked_add(1).expect("entry count fits u32");
                } else {
                    updated.push(CapLockUpdate {
                        crate_name: String::from_str(new_e.crate_name.as_str()),
                        old_version: String::from_str(old_e.version.as_str()),
                        new_version: String::from_str(new_e.version.as_str()),
                        old_tree_hash: old_e.blake3_tree_hash,
                        new_tree_hash: new_e.blake3_tree_hash,
                        old_caps: old_e.granted_caps,
                        new_caps: new_e.granted_caps,
                        dropped_caps: old_e.granted_caps.difference(new_e.granted_caps),
                        unsafe_removed: old_e.unsafe_digest.is_some()
                            && new_e.unsafe_digest.is_none(),
                    });
                }

                i += 1;
                j += 1;
            }
        }
    }

    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(CAP_LOCK_PROOF_DOMAIN);
    hash_lock_entries(&mut hasher, old_lock, old_idx);
    hash_lock_entries(&mut hasher, new_lock, new_idx);

    Ok(CapLockDiff {
        added: LinearGuard::dismiss(added),
        updated: LinearGuard::dismiss(updated),
        removed: LinearGuard::dismiss(removed),
        unchanged_count,
        transition_digest: hasher.finalize(),
    })
}

fn push_u16(out: &mut Vec<u8>, v: u16)
using alloc: Alloc<'_>
{
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_u32(out: &mut Vec<u8>, v: u32)
using alloc: Alloc<'_>
{
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_str(out: &mut Vec<u8>, s: &str)
using alloc: Alloc<'_>
{
    let len = u32::try_from(s.len()).expect("string length fits u32");
    push_u32(out, len);
    out.extend_from_slice(s.as_bytes());
}

/// Deterministically encodes `entries` into canonical `BZCLK01` binary format sorted by
/// `crate_name`.
pub fn encode_cap_lock(entries: &[CapLockEntry]) -> Result<Vec<u8>, CapLockCodecError>
using alloc: Alloc<'_>
{
    let cap = alloc;
    let count = entries.len();
    if count > usize::try_from(MAX_CAP_LOCK_ENTRIES).expect("u32 fits usize") {
        return Err(CapLockCodecError::TooManyEntries { count });
    }

    let mut order = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(cap));
    for i in 0..count {
        order.push(i);
    }
    order
        .as_mut_slice()
        .sort_unstable_by(|&a, &b| entries[a].crate_name.as_str().cmp(entries[b].crate_name.as_str()));

    // Validate every entry and compute the exact encoded payload length BEFORE allocating `out`.
    let mut total_bytes = CAP_LOCK_MAGIC.len() + 1 + 4;
    let order_slice = order.as_slice();
    for (pos, &idx) in order_slice.iter().enumerate() {
        let entry_index = u32::try_from(pos).expect("entry index fits u32");
        let e = &entries[idx];
        if CapMask::from_raw(e.granted_caps.bits()).is_none() {
            return Err(CapLockCodecError::InvalidCapMask {
                entry_index,
                raw_bits: e.granted_caps.bits(),
            });
        }
        if pos > 0 {
            let prev = &entries[order_slice[pos - 1]];
            if prev.crate_name.as_str() == e.crate_name.as_str() {
                return Err(CapLockCodecError::DuplicateCrate { entry_index });
            }
        }
        let unsafe_bytes = if e.unsafe_digest.is_some() { 32usize } else { 0usize };
        let entry_bytes = 4usize
            .checked_add(e.crate_name.len())
            .and_then(|n| n.checked_add(4))
            .and_then(|n| n.checked_add(e.version.len()))
            .and_then(|n| n.checked_add(32 + 2 + 1))
            .and_then(|n| n.checked_add(unsafe_bytes));
        match entry_bytes.and_then(|eb| total_bytes.checked_add(eb)) {
            Some(next_total) if next_total <= MAX_CAP_LOCK_BYTES => {
                total_bytes = next_total;
            }
            Some(next_total) => {
                return Err(CapLockCodecError::PayloadTooLarge {
                    len: next_total,
                    max: MAX_CAP_LOCK_BYTES,
                });
            }
            None => {
                return Err(CapLockCodecError::PayloadTooLarge {
                    len: usize::MAX,
                    max: MAX_CAP_LOCK_BYTES,
                });
            }
        }
    }

    let mut out = LinearGuard::new(Vec::<u8>::with_capacity(total_bytes), |v| v.drop_with(cap));
    out.extend_from_slice(&CAP_LOCK_MAGIC);
    out.push(CAP_LOCK_VERSION);
    push_u32(&mut out, u32::try_from(count).expect("count fits u32"));

    for &idx in order.as_slice() {
        let e = &entries[idx];
        push_str(&mut out, e.crate_name.as_str());
        push_str(&mut out, e.version.as_str());
        out.extend_from_slice(&e.blake3_tree_hash);
        push_u16(&mut out, e.granted_caps.bits());
        match e.unsafe_digest {
            Some(digest) => {
                out.push(1);
                out.extend_from_slice(&digest);
            }
            None => {
                out.push(0);
            }
        }
    }

    Ok(LinearGuard::dismiss(out))
}

struct LockCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> LockCursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    fn take_exact<const N: usize>(&mut self) -> Result<[u8; N], CapLockCodecError> {
        let end = self.pos.checked_add(N).ok_or(CapLockCodecError::Truncated)?;
        let slice = self.bytes.get(self.pos..end).ok_or(CapLockCodecError::Truncated)?;
        self.pos = end;
        slice.try_into().map_err(|_| CapLockCodecError::Truncated)
    }

    fn take_u8(&mut self) -> Result<u8, CapLockCodecError> {
        let [b] = self.take_exact::<1>()?;
        Ok(b)
    }

    fn take_u16(&mut self) -> Result<u16, CapLockCodecError> {
        Ok(u16::from_le_bytes(self.take_exact::<2>()?))
    }

    fn take_u32(&mut self) -> Result<u32, CapLockCodecError> {
        Ok(u32::from_le_bytes(self.take_exact::<4>()?))
    }

    fn take_str(&mut self) -> Result<String, CapLockCodecError>
    using alloc: Alloc<'_>
    {
        let len = usize::try_from(self.take_u32()?).map_err(|_| CapLockCodecError::Truncated)?;
        let end = self.pos.checked_add(len).ok_or(CapLockCodecError::Truncated)?;
        let slice = self.bytes.get(self.pos..end).ok_or(CapLockCodecError::Truncated)?;
        self.pos = end;
        let text = core::str::from_utf8(slice).map_err(|_| CapLockCodecError::InvalidUtf8)?;
        Ok(String::from_str(text))
    }
}

/// Decodes and strictly validates a canonical `BZCLK01` capability lockfile.
///
/// Rejects oversized inputs, invalid magic/version, truncated or trailing bytes, invalid UTF-8,
/// unknown capability mask bits, invalid `unsafe_digest` tags, duplicate crates, and
/// non-canonical entry ordering.
pub fn decode_cap_lock(bytes: &[u8]) -> Result<Vec<CapLockEntry>, CapLockCodecError>
using alloc: Alloc<'_>
{
    let cap = alloc;
    if bytes.len() > MAX_CAP_LOCK_BYTES {
        return Err(CapLockCodecError::PayloadTooLarge {
            len: bytes.len(),
            max: MAX_CAP_LOCK_BYTES,
        });
    }

    let mut cur = LockCursor::new(bytes);
    let magic = cur.take_exact::<7>()?;
    if magic != CAP_LOCK_MAGIC {
        return Err(CapLockCodecError::InvalidMagic);
    }
    let version = cur.take_u8()?;
    if version != CAP_LOCK_VERSION {
        return Err(CapLockCodecError::UnsupportedVersion { version });
    }
    let count = cur.take_u32()?;
    if count > MAX_CAP_LOCK_ENTRIES {
        return Err(CapLockCodecError::TooManyEntries {
            count: usize::try_from(count).expect("u32 fits usize"),
        });
    }

    let mut entries = LinearGuard::new(Vec::<CapLockEntry>::new(), |v| {
        v.drop_with_alloc_elems(cap);
    });
    for entry_index in 0..count {
        let crate_name = LinearGuard::new(cur.take_str()?, |s| s.drop_with(cap));
        let version_str = LinearGuard::new(cur.take_str()?, |s| s.drop_with(cap));
        let blake3_tree_hash = cur.take_exact::<32>()?;
        let raw_bits = cur.take_u16()?;
        let granted_caps = CapMask::from_raw(raw_bits)
            .ok_or(CapLockCodecError::InvalidCapMask { entry_index, raw_bits })?;
        let unsafe_tag = cur.take_u8()?;
        let unsafe_digest = match unsafe_tag {
            0 => None,
            1 => Some(cur.take_exact::<32>()?),
            tag => return Err(CapLockCodecError::InvalidUnsafeTag { entry_index, tag }),
        };

        if let Some(prev) = entries.as_slice().last() {
            match prev.crate_name.as_str().cmp(crate_name.as_str()) {
                Ordering::Less => {}
                Ordering::Equal => {
                    return Err(CapLockCodecError::DuplicateCrate { entry_index });
                }
                Ordering::Greater => {
                    return Err(CapLockCodecError::NonCanonicalOrder { entry_index });
                }
            }
        }

        entries.push(CapLockEntry {
            crate_name: LinearGuard::dismiss(crate_name),
            version: LinearGuard::dismiss(version_str),
            blake3_tree_hash,
            granted_caps,
            unsafe_digest,
        });
    }

    if cur.remaining() != 0 {
        return Err(CapLockCodecError::TrailingBytes { remaining: cur.remaining() });
    }

    Ok(LinearGuard::dismiss(entries))
}
