//! Unified `#![no_std]` `#![forbid(unsafe_code)]` `#![blaze::sans_io]` deterministic hypervisor
//! Sentry core (`hvbox` on macOS `Hypervisor.framework` + KVM on Linux) serving `build.rs`,
//! `Command::new` spawns, and persistent pooled proc-macro RPCs over one shared state machine.
//!
//! Design invariants:
//! - **Zero host leakage (Rules 14, 21, 25, 75):** No ambient clock, entropy, PID, UID, host path,
//!   host inode, host mtime, or host directory ordering can ever cross into the guest. Every
//!   guest-visible observation is a pure function of `step_key`, `Machine`, `Personality`, and
//!   declared mount inputs.
//! - **macOS SPTM safety by construction (Rules 73, 74):** [`GuestRamBacking::AnonymousPrivate`]
//!   is the sole representable guest RAM backing; [`HypervisorMemoryPolicy::verify_region`]
//!   refuses file-backed, `MAP_SHARED`, `MAP_JIT`, host-executable, and dyld-shared-cache
//!   mappings before a [`VerifiedGuestMemoryRegion`] proof token can exist, making the
//!   2026-11-16 macOS SPTM `VIOLATION_ILLEGAL_MAPPING_TYPE` kernel panic impossible.
//! - **One concept, one home (Rule 30):** Reuses [`SpawnRequest`], [`MACHINE_V1`], [`Machine`],
//!   [`Personality`], [`fixed_env`], [`Seen`], [`Written`], [`Status`], [`Put`], [`Take`], and
//!   [`crate::digest`] directly with zero duplication.
//! - **Bounded resources (Rule 18):** Every table, ring buffer, path depth, and entropy draw has
//!   an explicit compile-time ceiling and returns a typed error when exceeded.

#![forbid(unsafe_code)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::cmp::Ordering;

use blaze_ids::{ContentId, Hasher};
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

use crate::answer::{Seen, Status, Written};
use crate::digest::{dir_digest, env_digest, file_digest};
use crate::guarded::{GuardedString, GuardedVec, InsertError};
use crate::linux_sentry::MAX_EXEC_ARGS;
use crate::linux_vm::{CowVfs, MAX_PATH_LEN};
use crate::request::{MACHINE_V1, Machine, Personality, SpawnRequest, fixed_env};
use crate::{Malformed, Put, Take};

// ---------------------------------------------------------------------------
// Deterministic Machine, Clock, PRNG, and Resource Bounds
// ---------------------------------------------------------------------------

/// Fixed epoch (`1970-01-01T00:00:00Z`) matching `SOURCE_DATE_EPOCH=0`.
pub const SOURCE_DATE_EPOCH_SECS: u64 = 0;
/// Deterministic nanosecond advance per virtual clock or counter trap (1 microsecond).
pub const VIRTUAL_NS_PER_STEP: u64 = 1_000;
/// Synthetic ARMv8 generic timer frequency exposed in `CNTFRQ_EL0` (24 MHz).
pub const VIRTUAL_COUNTER_FREQ_HZ: u64 = 24_000_000;
/// Synthetic `CNTVCT_EL0` ticks per virtual step (24 ticks = 1 us at 24 MHz).
pub const VIRTUAL_COUNTER_TICKS_PER_STEP: u64 = 24;

/// Fixed synthetic guest process ID (`getpid`).
pub const GUEST_PID: u32 = 1000;
/// Fixed synthetic guest thread ID (`gettid`).
pub const GUEST_TID: u32 = 1000;
/// Fixed synthetic guest user ID.
pub const GUEST_UID: u32 = 1000;
/// Fixed synthetic guest group ID.
pub const GUEST_GID: u32 = 1000;
/// Fixed synthetic filesystem device number.
pub const GUEST_DEV: u64 = 1;
/// Fixed synthetic modification timestamp in nanoseconds (`mtime = 0`).
pub const GUEST_FIXED_MTIME_NS: u64 = 0;
/// First guest file descriptor returned by `OpenAt` (after stdin=0, stdout=1, stderr=2).
pub const FIRST_GUEST_FD: u32 = 3;

/// Fixed `uname` identity fields (cross-OS identical regardless of macOS or Linux host).
pub const GUEST_UNAME_SYSNAME: &str = "Linux";
pub const GUEST_UNAME_NODENAME: &str = "blaze";
pub const GUEST_UNAME_RELEASE: &str = "7.0.0-blaze";
pub const GUEST_UNAME_VERSION: &str = "#1 SMP Blaze Deterministic 1970-01-01";
pub const GUEST_UNAME_MACHINE: &str = "aarch64";

/// Extra deterministic archive timestamp variable enforced alongside [`fixed_env`].
pub const ZERO_AR_DATE_ENV: (&str, &str) = ("ZERO_AR_DATE", "1");
/// Number of canonical fixed environment variables enforced by the Sentry.
pub const SENTRY_FIXED_ENV_COUNT: usize = 5;

/// Bounded limits enforced by [`DeterministicSentry`] (Rule 18).
pub const MAX_GETRANDOM_LEN: u16 = 4096;
pub const MAX_PATH_COMPONENTS: usize = 64;
pub const MAX_OPEN_FDS: usize = 256;
pub const MAX_VFS_ENTRIES: usize = 16_384;
pub const MAX_READ_LOG_ENTRIES: usize = 32_768;
pub const MAX_RPC_FRAME_BYTES: usize = 1 << 20;

/// BLAKE3 domain strings for Sentry cryptographic streams and canonical digests.
const PRNG_DOMAIN: &str = "blaze v2 sentry prng 1";
const READDIR_LIST_DOMAIN: &str = "blaze v2 sentry readdir 1";
const READLOG_DOMAIN: &str = "blaze v2 sentry readlog 1";
const OUTPUTS_DOMAIN: &str = "blaze v2 sentry outputs 1";
const MACRO_EXPAND_DOMAIN: &str = "blaze v2 sentry macro expand 1";
const SPAWN_TOOL_DOMAIN: &str = "blaze v2 sentry spawn tool 1";

/// Wire magic and protocol version for [`GuestRpcMsg`] frames on [`RpcRing`].
pub const RPC_WIRE_MAGIC: u32 = u32::from_le_bytes(*b"BZRP");
pub const RPC_PROTOCOL_VERSION: u16 = 1;

/// Linux KVM memory region flags matching `linux/kvm.h`.
pub const KVM_MEM_READONLY: u32 = 1 << 1;

/// macOS `Hypervisor.framework` stage-2 permission bits matching `Hypervisor/hv_vm_types.h`.
pub const HV_MEMORY_READ: u64 = 1 << 0;
pub const HV_MEMORY_WRITE: u64 = 1 << 1;
pub const HV_MEMORY_EXEC: u64 = 1 << 2;

/// Windows Hypervisor Platform (`WHPX`) GPA mapping permission bits matching `WinHvPlatformDefs.h`.
pub const WHV_MAP_GPA_RANGE_FLAG_READ: u32 = 1 << 0;
pub const WHV_MAP_GPA_RANGE_FLAG_WRITE: u32 = 1 << 1;
pub const WHV_MAP_GPA_RANGE_FLAG_EXECUTE: u32 = 1 << 2;

/// Returns the 5 sorted deterministic environment variables enforced by the Sentry:
/// the 4 entries of [`fixed_env`] (`LANG=C`, `LC_ALL=C`, `SOURCE_DATE_EPOCH=0`, `TZ=UTC0`)
/// plus `ZERO_AR_DATE=1`.
pub fn sentry_fixed_env() -> [(&'static str, &'static str); SENTRY_FIXED_ENV_COUNT] {
    let [lang, locale, source_epoch, tz] = fixed_env();
    [lang, locale, source_epoch, tz, ZERO_AR_DATE_ENV]
}

// ---------------------------------------------------------------------------
// Strong Newtypes & POSIX-Style Typed Errno (Rule 73)
// ---------------------------------------------------------------------------

/// Synthetic guest file descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct VirtualFd(pub u32);

/// Synthetic guest inode number (`1..=N`), assigned strictly in canonical sorted order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct VirtualInode(pub u64);

/// Monotonic RPC correlation identifier on the persistent worker micro-VM ring.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct RpcCallId(pub u64);

/// Typed POSIX errno returned to the guest on refused or missing traps.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u16)]
pub enum SentryErrno {
    /// Operation not permitted (network, forbidden syscall, policy refusal).
    EPERM = 1,
    /// No such file or directory (absent path inside or outside mounted view).
    ENOENT = 2,
    /// Bad file descriptor.
    EBADF = 9,
    /// Permission denied (path traversal escape `..` above root, write to read-only mount).
    EACCES = 13,
    /// File exists.
    EEXIST = 17,
    /// Not a directory.
    ENOTDIR = 20,
    /// Is a directory.
    EISDIR = 21,
    /// Invalid argument (NUL in path, oversized `GetRandom`, malformed RPC).
    EINVAL = 22,
    /// Too many open files (`MAX_OPEN_FDS` reached).
    EMFILE = 24,
    /// No space left / bounded table cap reached.
    ENOSPC = 28,
    /// Read-only filesystem.
    EROFS = 30,
    /// Name or path depth too long (`MAX_PATH_COMPONENTS` reached).
    ENAMETOOLONG = 36,
}

// Guest errno describes exhaustion of the bounded sentry, independent of
// whether the host refused a layout or the requested size overflowed.
impl From<AllocFailure> for SentryErrno {
    fn from(failure: AllocFailure) -> Self {
        match failure {
            AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. } => Self::ENOSPC,
        }
    }
}

impl SentryErrno {
    pub(crate) fn to_u16(self) -> u16 {
        match self {
            SentryErrno::EPERM => 1,
            SentryErrno::ENOENT => 2,
            SentryErrno::EBADF => 9,
            SentryErrno::EACCES => 13,
            SentryErrno::EEXIST => 17,
            SentryErrno::ENOTDIR => 20,
            SentryErrno::EISDIR => 21,
            SentryErrno::EINVAL => 22,
            SentryErrno::EMFILE => 24,
            SentryErrno::ENOSPC => 28,
            SentryErrno::EROFS => 30,
            SentryErrno::ENAMETOOLONG => 36,
        }
    }

    fn from_u16(raw: u16) -> Option<SentryErrno> {
        match raw {
            1 => Some(SentryErrno::EPERM),
            2 => Some(SentryErrno::ENOENT),
            9 => Some(SentryErrno::EBADF),
            13 => Some(SentryErrno::EACCES),
            17 => Some(SentryErrno::EEXIST),
            20 => Some(SentryErrno::ENOTDIR),
            21 => Some(SentryErrno::EISDIR),
            22 => Some(SentryErrno::EINVAL),
            24 => Some(SentryErrno::EMFILE),
            28 => Some(SentryErrno::ENOSPC),
            30 => Some(SentryErrno::EROFS),
            36 => Some(SentryErrno::ENAMETOOLONG),
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------
// HypervisorMemoryPolicy Proof Type (Rules 73 & 74 — macOS SPTM + Linux KVM)
// ---------------------------------------------------------------------------

/// Target hypervisor driver kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HypervisorBackendKind {
    /// macOS `Hypervisor.framework` (`hv_vm_map` with SPTM stage-2 page typing).
    MacOsHypervisorFramework,
    /// Linux `/dev/kvm` (`KVM_SET_USER_MEMORY_REGION`).
    LinuxKvm,
    /// Windows Hypervisor Platform (`WHvMapGpaRange` over `AnonymousPrivateGuestRam`).
    WindowsWhpx,
}

/// The SOLE representable host backing for guest physical RAM.
///
/// File-backed `mmap` and dyld-shared-cache mappings are unrepresentable in this type, so a
/// driver that accepts [`VerifiedGuestMemoryRegion`] cannot pass `XNU_USER_EXEC` pages to
/// `hv_vm_map` (eliminating the 2026-11-16 macOS SPTM kernel panic by construction).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GuestRamBacking {
    /// Fresh anonymous private host memory (`MAP_ANON | MAP_PRIVATE`, `PROT_READ | PROT_WRITE`).
    AnonymousPrivate,
}

/// Host backing source presented for one-time verification by [`HypervisorMemoryPolicy`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HostBackingSource {
    /// `MAP_ANON | MAP_PRIVATE`: accepted.
    AnonymousPrivate,
    /// `MAP_ANON | MAP_SHARED`: refused.
    AnonymousShared,
    /// File-backed `mmap`: refused (SPTM violation risk on macOS).
    FileBacked,
    /// Host dyld shared cache / shared region: refused (2026-11-16 macOS SPTM panic cause).
    DyldSharedCache,
}

/// Host page protection presented for one-time verification by [`HypervisorMemoryPolicy`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HostPageProt {
    /// `PROT_READ | PROT_WRITE` on host: accepted.
    ReadWrite,
    /// Host-executable mapping (`PROT_EXEC`): refused (`XNU_USER_EXEC` in stage-2).
    Executable,
    /// `MAP_JIT` host mapping: refused.
    Jit,
}

/// Guest stage-2 access permissions requested for a verified guest RAM slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GuestStage2Access {
    ReadOnly,
    ReadWrite,
    ReadExec,
    ReadWriteExec,
}

impl GuestStage2Access {
    /// Stage-2 permission bitmask for macOS `hv_vm_map`.
    pub const fn macos_hv_flags(self) -> u64 {
        match self {
            GuestStage2Access::ReadOnly => HV_MEMORY_READ,
            GuestStage2Access::ReadWrite => HV_MEMORY_READ | HV_MEMORY_WRITE,
            GuestStage2Access::ReadExec => HV_MEMORY_READ | HV_MEMORY_EXEC,
            GuestStage2Access::ReadWriteExec => HV_MEMORY_READ | HV_MEMORY_WRITE | HV_MEMORY_EXEC,
        }
    }

    /// Region flags for Linux `struct kvm_userspace_memory_region`.
    pub const fn linux_kvm_flags(self) -> u32 {
        match self {
            GuestStage2Access::ReadOnly | GuestStage2Access::ReadExec => KVM_MEM_READONLY,
            GuestStage2Access::ReadWrite | GuestStage2Access::ReadWriteExec => 0,
        }
    }

    /// GPA mapping permission bitmask for Windows `WHvMapGpaRange`.
    pub const fn windows_whpx_flags(self) -> u32 {
        match self {
            GuestStage2Access::ReadOnly => WHV_MAP_GPA_RANGE_FLAG_READ,
            GuestStage2Access::ReadWrite => {
                WHV_MAP_GPA_RANGE_FLAG_READ | WHV_MAP_GPA_RANGE_FLAG_WRITE
            }
            GuestStage2Access::ReadExec => {
                WHV_MAP_GPA_RANGE_FLAG_READ | WHV_MAP_GPA_RANGE_FLAG_EXECUTE
            }
            GuestStage2Access::ReadWriteExec => {
                WHV_MAP_GPA_RANGE_FLAG_READ
                    | WHV_MAP_GPA_RANGE_FLAG_WRITE
                    | WHV_MAP_GPA_RANGE_FLAG_EXECUTE
            }
        }
    }
}

/// Linux KVM `struct kvm_userspace_memory_region` layout metadata (host-pointer-free).
///
/// Carries a relative `backing_offset` within the driver's owned anonymous RAM arena rather than
/// a raw host pointer so the sans-IO core never handles host addresses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct KvmUserMemoryRegion {
    pub slot: u32,
    pub flags: u32,
    pub guest_phys_addr: u64,
    pub memory_size: u64,
    pub backing_offset: u64,
}

/// Request presented once to [`HypervisorMemoryPolicy::verify_region`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct GuestRegionRequest {
    pub slot_id: u32,
    pub guest_phys_addr: u64,
    pub size_bytes: u64,
    pub backing_offset: u64,
    pub source: HostBackingSource,
    pub host_prot: HostPageProt,
    pub stage2_access: GuestStage2Access,
}

/// Typed refusal produced by [`HypervisorMemoryPolicy::verify_region`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MemoryPolicyError {
    FileBackedForbidden,
    DyldSharedCacheForbidden,
    SharedMappingForbidden,
    HostExecutableForbidden,
    HostJitForbidden,
    ZeroSize,
    InvalidPageSize { page_size: u32 },
    InvalidMachine,
    UnalignedAddress { addr: u64, page_size: u32 },
    UnalignedSize { size: u64, page_size: u32 },
    UnalignedBackingOffset { offset: u64, page_size: u32 },
    AddressOverflow { addr: u64, size: u64 },
    ExceedsMachineMemory { end: u64, limit: u64 },
}

/// Proof token witnessing that a guest physical RAM region obeys the cross-OS SPTM + KVM
/// safety invariant (Rule 74: verified once, private fields, unforgeable outside this module).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VerifiedGuestMemoryRegion {
    backing: GuestRamBacking,
    backend: HypervisorBackendKind,
    stage2_access: GuestStage2Access,
    macos_hv_flags: u64,
    kvm_region: KvmUserMemoryRegion,
}

impl VerifiedGuestMemoryRegion {
    pub const fn backing(&self) -> GuestRamBacking {
        self.backing
    }

    pub const fn backend(&self) -> HypervisorBackendKind {
        self.backend
    }

    pub const fn stage2_access(&self) -> GuestStage2Access {
        self.stage2_access
    }

    pub const fn macos_hv_flags(&self) -> u64 {
        self.macos_hv_flags
    }

    pub const fn kvm_region(&self) -> KvmUserMemoryRegion {
        self.kvm_region
    }

    pub const fn guest_phys_addr(&self) -> u64 {
        self.kvm_region.guest_phys_addr
    }

    pub const fn size_bytes(&self) -> u64 {
        self.kvm_region.memory_size
    }

    pub const fn slot_id(&self) -> u32 {
        self.kvm_region.slot
    }
}

/// Cross-OS hypervisor memory policy enforcing macOS SPTM anonymous-private RAM and Linux KVM
/// alignment/bounds invariants.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HypervisorMemoryPolicy {
    backend: HypervisorBackendKind,
    machine: Machine,
}

// Supported stage-2 granules. Constructing the mask here keeps the page
// conversion const-compatible and validates the arena before any range math.
const fn guest_page_mask(machine: Machine) -> Result<u64, MemoryPolicyError> {
    let mask = match machine.page {
        4096 => 4095u64,
        16384 => 16383,
        65536 => 65535,
        page_size => return Err(MemoryPolicyError::InvalidPageSize { page_size }),
    };
    if !machine.is_valid() || machine.memory & mask != 0 {
        return Err(MemoryPolicyError::InvalidMachine);
    }
    Ok(mask)
}

impl HypervisorMemoryPolicy {
    /// Creates a policy for `backend` bounded by `machine` (use [`MACHINE_V1`] by default).
    pub const fn new(backend: HypervisorBackendKind, machine: Machine) -> HypervisorMemoryPolicy {
        HypervisorMemoryPolicy { backend, machine }
    }

    /// Convenience policy for macOS `Hypervisor.framework` on [`MACHINE_V1`].
    pub const fn macos_v1() -> HypervisorMemoryPolicy {
        HypervisorMemoryPolicy::new(HypervisorBackendKind::MacOsHypervisorFramework, MACHINE_V1)
    }

    /// Convenience policy for Linux KVM on [`MACHINE_V1`].
    pub const fn linux_kvm_v1() -> HypervisorMemoryPolicy {
        HypervisorMemoryPolicy::new(HypervisorBackendKind::LinuxKvm, MACHINE_V1)
    }

    /// Convenience policy for Windows Hypervisor Platform (`WHPX`) on [`MACHINE_V1`].
    pub const fn windows_whpx_v1() -> HypervisorMemoryPolicy {
        HypervisorMemoryPolicy::new(HypervisorBackendKind::WindowsWhpx, MACHINE_V1)
    }

    pub const fn backend(&self) -> HypervisorBackendKind {
        self.backend
    }

    pub const fn machine(&self) -> Machine {
        self.machine
    }

    /// Verifies `req` once and mints a [`VerifiedGuestMemoryRegion`] proof token.
    ///
    /// Refuses file-backed mappings, dyld shared cache mappings, shared anonymous mappings,
    /// host-executable pages, `MAP_JIT` pages, unaligned addresses/sizes, zero-sized regions,
    /// address overflows, and regions exceeding `self.machine.memory`.
    pub const fn verify_region(
        &self,
        req: GuestRegionRequest,
    ) -> Result<VerifiedGuestMemoryRegion, MemoryPolicyError> {
        let backing = match req.source {
            HostBackingSource::AnonymousPrivate => GuestRamBacking::AnonymousPrivate,
            HostBackingSource::AnonymousShared => {
                return Err(MemoryPolicyError::SharedMappingForbidden);
            }
            HostBackingSource::FileBacked => return Err(MemoryPolicyError::FileBackedForbidden),
            HostBackingSource::DyldSharedCache => {
                return Err(MemoryPolicyError::DyldSharedCacheForbidden);
            }
        };
        match req.host_prot {
            HostPageProt::ReadWrite => {}
            HostPageProt::Executable => return Err(MemoryPolicyError::HostExecutableForbidden),
            HostPageProt::Jit => return Err(MemoryPolicyError::HostJitForbidden),
        }
        if req.size_bytes == 0 {
            return Err(MemoryPolicyError::ZeroSize);
        }
        let page = self.machine.page;
        let mask = match guest_page_mask(self.machine) {
            Ok(mask) => mask,
            Err(error) => return Err(error),
        };
        if req.guest_phys_addr & mask != 0 {
            return Err(MemoryPolicyError::UnalignedAddress {
                addr: req.guest_phys_addr,
                page_size: page,
            });
        }
        if req.size_bytes & mask != 0 {
            return Err(MemoryPolicyError::UnalignedSize {
                size: req.size_bytes,
                page_size: page,
            });
        }
        if req.backing_offset & mask != 0 {
            return Err(MemoryPolicyError::UnalignedBackingOffset {
                offset: req.backing_offset,
                page_size: page,
            });
        }
        let Some(end) = req.guest_phys_addr.checked_add(req.size_bytes) else {
            return Err(MemoryPolicyError::AddressOverflow {
                addr: req.guest_phys_addr,
                size: req.size_bytes,
            });
        };
        if end > self.machine.memory {
            return Err(MemoryPolicyError::ExceedsMachineMemory {
                end,
                limit: self.machine.memory,
            });
        }
        let Some(backing_end) = req.backing_offset.checked_add(req.size_bytes) else {
            return Err(MemoryPolicyError::AddressOverflow {
                addr: req.backing_offset,
                size: req.size_bytes,
            });
        };
        if backing_end > self.machine.memory {
            return Err(MemoryPolicyError::ExceedsMachineMemory {
                end: backing_end,
                limit: self.machine.memory,
            });
        }
        let kvm_region = KvmUserMemoryRegion {
            slot: req.slot_id,
            flags: req.stage2_access.linux_kvm_flags(),
            guest_phys_addr: req.guest_phys_addr,
            memory_size: req.size_bytes,
            backing_offset: req.backing_offset,
        };
        Ok(VerifiedGuestMemoryRegion {
            backing,
            backend: self.backend,
            stage2_access: req.stage2_access,
            macos_hv_flags: req.stage2_access.macos_hv_flags(),
            kvm_region,
        })
    }
}

// ---------------------------------------------------------------------------
// Virtual Filesystem Mounts, Canonicalization, Synthetic Inodes, and ReadLog
// ---------------------------------------------------------------------------

/// Access policy for a mounted virtual filesystem root.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MountAccess {
    ReadOnly,
    ReadWrite,
}

/// The four canonical guest filesystem roots exposed by [`DeterministicSentry`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MountRoot {
    /// `/out`: read-write step output tree (collected into [`SpawnAnswer::written`]).
    Out,
    /// `/package`: read-only crate source tree.
    Package,
    /// `/tmp`: read-write ephemeral scratch tree (wiped on `reset_ephemeral_state`).
    Tmp,
    /// `/workspace`: read-only workspace tree.
    Workspace,
}

impl MountRoot {
    /// Canonical guest mount prefix.
    pub const fn prefix(self) -> &'static str {
        match self {
            MountRoot::Out => "/out",
            MountRoot::Package => "/package",
            MountRoot::Tmp => "/tmp",
            MountRoot::Workspace => "/workspace",
        }
    }

    /// Read/write policy of this mount.
    pub const fn access(self) -> MountAccess {
        match self {
            MountRoot::Package | MountRoot::Workspace => MountAccess::ReadOnly,
            MountRoot::Out | MountRoot::Tmp => MountAccess::ReadWrite,
        }
    }

    /// Fixed deterministic root directory inode (`1..=4`, sorted by canonical prefix).
    pub const fn root_inode(self) -> VirtualInode {
        match self {
            MountRoot::Out => VirtualInode(1),
            MountRoot::Package => VirtualInode(2),
            MountRoot::Tmp => VirtualInode(3),
            MountRoot::Workspace => VirtualInode(4),
        }
    }

    /// Matches a canonical guest path's leading mount root.
    pub fn from_canonical_path(path: &str) -> Option<MountRoot> {
        const ROOTS: [MountRoot; 4] = [
            MountRoot::Out,
            MountRoot::Package,
            MountRoot::Tmp,
            MountRoot::Workspace,
        ];
        for root in ROOTS {
            let prefix = root.prefix();
            if path == prefix {
                return Some(root);
            }
            if let Some(rest) = path.strip_prefix(prefix) {
                if rest.starts_with('/') {
                    return Some(root);
                }
            }
        }
        None
    }
}

/// File type inside the virtual filesystem.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum VirtualNodeKind {
    File = 1,
    Dir = 2,
}

impl VirtualNodeKind {
    pub const fn posix_mode(self) -> u32 {
        match self {
            VirtualNodeKind::File => 0o100644,
            VirtualNodeKind::Dir => 0o040755,
        }
    }
}

/// Raw entry fed from a host driver (or simulated host in a DST) when seeding mounts.
///
/// Notice `host_inode`, `host_mtime_ns`, and `host_origin_path` are explicitly accepted here and
/// **discarded** upon ingestion so no host state can leak into the guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostMountEntry<'h> {
    /// Guest-relative or mounted canonical path (e.g. `"/package/src/lib.rs"`).
    pub guest_path: &'h str,
    pub kind: VirtualNodeKind,
    /// File bytes (empty for directories).
    pub bytes: &'h [u8],
    /// Ignored host metadata carried to prove the Sentry strips it cleanly.
    pub host_inode: u64,
    /// Ignored host timestamp carried to prove the Sentry forces `mtime = 0`.
    pub host_mtime_ns: u64,
    /// Ignored host root path carried to prove the Sentry never leaks host paths.
    pub host_origin_path: &'h str,
}

/// Raw host directory listing entry supplied to [`TrapEvent::ReadDirRaw`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostDirEntry<'h> {
    pub name: &'h str,
    pub kind: VirtualNodeKind,
    pub host_inode: u64,
    pub host_mtime_ns: u64,
}

/// Canonical virtual directory entry returned to the guest by `ReadDir`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VirtualDirEntry<'a> {
    pub name: GuardedString<'a>,
    pub kind: VirtualNodeKind,
    pub inode: VirtualInode,
    pub mtime_ns: u64,
}

/// Canonical metadata returned by `Stat`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VirtualStat {
    pub inode: VirtualInode,
    pub kind: VirtualNodeKind,
    pub size: u64,
    pub mode: u32,
    pub mtime_ns: u64,
    pub uid: u32,
    pub gid: u32,
    pub dev: u64,
}

/// Internal canonical VFS node.
#[derive(Clone, Debug, PartialEq, Eq)]
struct VfsNode<'a> {
    path: GuardedString<'a>,
    kind: VirtualNodeKind,
    inode: VirtualInode,
    bytes: GuardedVec<'a, u8>,
}

/// Result of resolving a guest path against `cwd` and the 4 mounted roots.
#[derive(Clone, Debug, PartialEq, Eq)]
struct ResolvedPath<'a> {
    canonical: GuardedString<'a>,
    mount: MountRoot,
}

/// Canonicalizes `raw_path` relative to canonical `cwd`, rejecting any NUL byte, depth overflow,
/// traversal above `/` (`..` past root), or escape outside the 4 mounted roots.
fn resolve_guest_path<'a>(
    cwd: &str,
    raw_path: &str,
) -> Result<ResolvedPath<'a>, SentryErrno> using alloc: Alloc<'a> {
    if raw_path.is_empty() {
        return Err(SentryErrno::ENOENT);
    }
    if raw_path.len() >= MAX_PATH_LEN {
        return Err(SentryErrno::ENAMETOOLONG);
    }
    if raw_path.bytes().any(|b| b == 0) {
        return Err(SentryErrno::EINVAL);
    }

    let mut stack: [&str; MAX_PATH_COMPONENTS] = [""; MAX_PATH_COMPONENTS];
    let mut depth: usize = 0;
    let mut saw_dotdot = false;

    if !raw_path.starts_with('/') {
        for part in cwd.split('/') {
            if part.is_empty() || part == "." {
                continue;
            }
            *stack.get_mut(depth).ok_or(SentryErrno::ENAMETOOLONG)? = part;
            depth = depth.strict_add(1);
        }
    }

    for part in raw_path.split('/') {
        if part.is_empty() || part == "." {
            continue;
        }
        if part == ".." {
            saw_dotdot = true;
            depth = depth.checked_sub(1).ok_or(SentryErrno::EACCES)?;
            continue;
        }
        *stack.get_mut(depth).ok_or(SentryErrno::ENAMETOOLONG)? = part;
        depth = depth.strict_add(1);
    }

    if depth == 0 {
        return Err(if saw_dotdot { SentryErrno::EACCES } else { SentryErrno::ENOENT });
    }

    let mut canonical = GuardedString::new();
    for part in stack.iter().take(depth) {
        if canonical.as_str().len().checked_add(1).and_then(|n| n.checked_add(part.len())).is_none_or(|n| n >= MAX_PATH_LEN) {
            return Err(SentryErrno::ENAMETOOLONG);
        }
        canonical.try_push('/')?;
        canonical.try_push_str(part)?;
    }

    let Some(mount) = MountRoot::from_canonical_path(canonical.as_str()) else {
        return Err(if saw_dotdot { SentryErrno::EACCES } else { SentryErrno::ENOENT });
    };

    Ok(ResolvedPath { canonical, mount })
}

/// Rule-21 dependency read log built directly over [`Seen`] (Rule 30: zero duplicate types).
#[derive(Debug)]
pub struct ReadLog<'a> {
    entries: Vec<Seen>,
    alloc: Alloc<'a>,
}

impl Clone for ReadLog<'_> {
    fn clone(&self) -> Self {
        with alloc = self.alloc {
            let mut entries = LinearGuard::new(Vec::with_capacity(self.entries.len()), |v: Vec<Seen>| {
                v.drop_with_alloc_elems(self.alloc);
            });
            for row in self.entries.iter() {
                entries.push(row.with_path(String::from_str(row.path())));
            }
            Self { entries: LinearGuard::dismiss(entries), alloc: self.alloc }
        }
    }
}

impl Drop for ReadLog<'_> {
    fn drop(&mut self) {
        blaze_own::replace_linear(&mut self.entries, Vec::new()).drop_with_alloc_elems(self.alloc);
    }
}

impl<'a> ReadLog<'a> {
    pub fn new(alloc: Alloc<'a>) -> ReadLog<'a> {
        ReadLog { entries: Vec::new(), alloc }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn clear(&mut self) {
        while let Some(row) = self.entries.pop() {
            row.drop_with(self.alloc);
        }
    }

    pub fn record_read(&mut self, path: &str, digest: ContentId) -> Result<(), SentryErrno> {
        if path.len() >= MAX_PATH_LEN {
            return Err(SentryErrno::ENAMETOOLONG);
        }
        let path = with alloc = self.alloc { String::try_from_str(path) }?;
        self.push_bounded(Seen::Read { path, digest })
    }

    pub fn record_miss(&mut self, path: &str) -> Result<(), SentryErrno> {
        if path.len() >= MAX_PATH_LEN {
            return Err(SentryErrno::ENAMETOOLONG);
        }
        let path = with alloc = self.alloc { String::try_from_str(path) }?;
        self.push_bounded(Seen::Miss { path })
    }

    pub fn record_list(&mut self, path: &str, digest: ContentId) -> Result<(), SentryErrno> {
        if path.len() >= MAX_PATH_LEN {
            return Err(SentryErrno::ENAMETOOLONG);
        }
        let path = with alloc = self.alloc { String::try_from_str(path) }?;
        self.push_bounded(Seen::List { path, digest })
    }

    pub fn record_env_read(&mut self, name: &str, value: Option<&str>) -> Result<(), SentryErrno> {
        if name.len() >= MAX_PATH_LEN || !crate::request::valid_env_entry(name, "") {
            return Err(SentryErrno::EINVAL);
        }
        let key = with alloc = self.alloc {
            let mut key = LinearGuard::new(
                String::try_from_str("env:")?,
                |s: String| s.drop_with(self.alloc),
            );
            key.try_push_str(name)?;
            LinearGuard::dismiss(key)
        };
        match value {
            Some(v) => self.push_bounded(Seen::Read { path: key, digest: env_digest(v.as_bytes()) }),
            None => self.push_bounded(Seen::Miss { path: key }),
        }
    }

    fn push_bounded(&mut self, #[blaze::consumes] row: Seen) -> Result<(), SentryErrno> {
        if self.entries.len() >= MAX_READ_LOG_ENTRIES {
            row.drop_with(self.alloc);
            return Err(SentryErrno::ENOSPC);
        }
        let pushed = with alloc = self.alloc { self.entries.try_push(row) };
        if let Err(refused) = pushed {
            refused.value.drop_with(self.alloc);
            return Err(SentryErrno::ENOSPC);
        }
        Ok(())
    }

    // Sort references so digesting a log never clones its paths. Only the exported
    // SpawnAnswer needs to own a copy of each distinct row.
    fn sorted_rows<'scratch>(&self) -> Result<GuardedVec<'scratch, &Seen>, AllocFailure> using alloc: Alloc<'scratch> {
        let mut rows = GuardedVec::new();
        rows.try_reserve(self.entries.len())?;
        for row in self.entries.iter() {
            rows.push(row);
        }
        rows.as_mut_slice().sort_unstable_by(|a, b| compare_seen(a, b));
        rows.dedup();
        Ok(rows)
    }

    /// Exports all recorded rows sorted strictly by `(path, kind)` and deduplicated, ready for
    /// [`crate::SpawnAnswer::new`].
    pub fn canonical_entries(&self) -> Result<Vec<Seen>, AllocFailure> using alloc: Alloc<'_> {
        let sorted = self.sorted_rows()?;
        let mut out = LinearGuard::new(Vec::try_with_capacity(sorted.len())?, move |v: Vec<Seen>| {
            v.drop_with_alloc_elems(alloc);
        });
        for &row in sorted.iter() {
            out.push(row.with_path(String::try_from_str(row.path())?));
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// Deterministic Rule-21 BLAKE3 digest over the canonical sorted, deduplicated read log.
    pub fn digest(&self) -> Result<ContentId, AllocFailure> using alloc: Alloc<'_> {
        let sorted = self.sorted_rows()?;
        let mut hasher = Hasher::new(READLOG_DOMAIN);
        let count = u64::try_from(sorted.len()).unwrap_or(u64::MAX);
        hasher.update(&count.to_le_bytes());
        for &row in sorted.iter() {
            hasher.update(&[seen_tag(row)]);
            hasher.part(row.path().as_bytes());
            match row {
                Seen::Read { digest, .. } | Seen::List { digest, .. } => {
                    hasher.id(digest);
                }
                Seen::Miss { .. } => {}
            }
        }
        Ok(hasher.finish())
    }
}

fn seen_tag(row: &Seen) -> u8 {
    match row {
        Seen::Read { .. } => 1,
        Seen::Miss { .. } => 2,
        Seen::List { .. } => 3,
    }
}

fn compare_seen(a: &Seen, b: &Seen) -> Ordering {
    a.path().cmp(b.path()).then_with(|| seen_tag(a).cmp(&seen_tag(b)))
}

// ---------------------------------------------------------------------------
// Virtual Syscall / `hvc` Trap Protocol
// ---------------------------------------------------------------------------

/// Clock domain passed to `ClockGettime`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VirtualClockId {
    Realtime,
    Monotonic,
    ProcessCpuTime,
}

/// Access mode requested by `OpenAt`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OpenMode {
    ReadOnly,
    WriteCreate,
    WriteTruncate,
}

/// Fixed `uname` identity returned by `TrapEvent::Uname`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UnameInfo {
    pub sysname: &'static str,
    pub nodename: &'static str,
    pub release: &'static str,
    pub version: &'static str,
    pub machine: &'static str,
}

/// Fixed machine info returned by `TrapEvent::SysInfo`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SysInfoReply {
    pub cpus: u16,
    pub page_size: u32,
    pub total_ram: u64,
    pub uptime_secs: u64,
    pub procs: u16,
}

/// Fixed environment snapshot returned by `TrapEvent::FixedEnv`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FixedEnvTable {
    pub entries: [(&'static str, &'static str); SENTRY_FIXED_ENV_COUNT],
}

/// Deterministic syscall / `hvc` trap delivered from the guest vCPU into [`DeterministicSentry`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrapEvent<'t> {
    /// `clock_gettime` -> deterministic virtual clock (`ns = step_tick * VIRTUAL_NS_PER_STEP`).
    ClockGettime { clock_id: VirtualClockId },
    /// Trapped ARMv8 `CNTVCT_EL0` / `CNTFRQ_EL0` counter read.
    VirtualCounter,
    /// `getrandom` / `getentropy` -> deterministic BLAKE3 counter-mode bytes.
    GetRandom { len: u16 },
    /// `openat` resolved through `/package` (RO), `/workspace` (RO), `/out` (RW), `/tmp` (RW).
    OpenAt { path: &'t str, mode: OpenMode },
    /// Writes bytes to a guest path (allowed only under `/out` and `/tmp`).
    WriteFile { path: &'t str, data: &'t [u8] },
    /// Writes bytes to an already-opened writable `VirtualFd`.
    WriteFd { fd: VirtualFd, data: &'t [u8] },
    /// Closes an open guest `VirtualFd`.
    CloseFd { fd: VirtualFd },
    /// `stat` / `fstatat` resolved through the mounted virtual filesystem.
    Stat { path: &'t str },
    /// `getdents64` / `getdirentries64` over the mounted virtual filesystem.
    ReadDir { path: &'t str },
    /// Normalizes a raw host-shuffled directory listing into deterministic sorted entries with
    /// synthetic inodes `1..=N` and `mtime = 0`, recording `Seen::List` in `ReadLog`.
    ReadDirRaw { path: &'t str, host_entries: &'t [HostDirEntry<'t>] },
    /// `uname` -> fixed [`MACHINE_V1`] identity (`aarch64`, `Linux 7.0.0-blaze`).
    Uname,
    /// `getpid` -> fixed `1000`.
    GetPid,
    /// `gettid` -> fixed `1000`.
    GetTid,
    /// `sysinfo` -> fixed `MACHINE_V1` hardware parameters (`ncpu=1`, `page=16384`, `ram=8 GiB`).
    SysInfo,
    /// `socket` -> unconditionally refused with `EPERM`.
    Socket { domain: u32, sock_type: u32, protocol: u32 },
    /// `connect` -> unconditionally refused with `EPERM`.
    Connect { fd: VirtualFd, addr_len: u32 },
    /// Queries the enforced 5-entry fixed deterministic environment table.
    FixedEnv,
    /// Queries one environment variable (fixed entries first, else traced lent lookup).
    GetEnv { name: &'t str },
}

/// Deterministic reply returned from [`DeterministicSentry::handle_trap`] back to the guest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TrapReply<'a> {
    Time {
        sec: u64,
        nsec: u64,
    },
    Counter {
        cntvct: u64,
        cntfrq: u64,
    },
    Random(GuardedVec<'a, u8>),
    Opened {
        fd: VirtualFd,
        inode: VirtualInode,
        kind: VirtualNodeKind,
        size: u64,
        content: Option<GuardedVec<'a, u8>>,
    },
    WrittenBytes {
        bytes_written: u64,
        inode: VirtualInode,
    },
    Closed,
    Stat(VirtualStat),
    DirEntries(GuardedVec<'a, VirtualDirEntry<'a>>),
    Uname(UnameInfo),
    Pid(u32),
    Tid(u32),
    SysInfo(SysInfoReply),
    FixedEnv(FixedEnvTable),
    EnvValue(Option<GuardedString<'a>>),
    Errno(SentryErrno),
}

// ---------------------------------------------------------------------------
// Persistent Pooled Guest RPC Protocol (`GuestRpcMsg`, `MacroExpandRpc`, `SpawnToolRpc`, `RpcRing`)
// ---------------------------------------------------------------------------

/// Proc-macro expansion request dispatched over the persistent worker micro-VM ring.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MacroExpandRpc<'a> {
    pub call_id: RpcCallId,
    pub step_key: ContentId,
    pub macro_id: ContentId,
    pub macro_name: GuardedString<'a>,
    pub input_tokens: GuardedVec<'a, u8>,
    pub cfg_digest: ContentId,
}

/// `Command::new` / build-script tool request dispatched over the persistent worker micro-VM ring.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpawnToolRpc<'a> {
    pub call_id: RpcCallId,
    pub step_key: ContentId,
    pub program: GuardedString<'a>,
    pub program_digest: [u8; 32],
    pub args: GuardedVec<'a, GuardedString<'a>>,
    pub cwd: GuardedString<'a>,
    pub stdin: GuardedVec<'a, u8>,
}

/// Pooled micro-VM RPC message framing proc-macro expansions, tool spawns, and ephemeral resets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GuestRpcMsg<'a> {
    MacroExpand(MacroExpandRpc<'a>),
    SpawnTool(SpawnToolRpc<'a>),
    ResetEphemeral {
        step_key: ContentId,
    },
    MacroExpandReply {
        call_id: RpcCallId,
        output_tokens: GuardedVec<'a, u8>,
        read_log_digest: ContentId,
        output_digest: ContentId,
    },
    SpawnToolReply {
        call_id: RpcCallId,
        status: Status,
        stdout: GuardedVec<'a, u8>,
        stderr: GuardedVec<'a, u8>,
        read_log_digest: ContentId,
        output_digest: ContentId,
    },
    ResetAck {
        invocation_seq: u64,
        step_key: ContentId,
    },
    Error {
        call_id: RpcCallId,
        errno: SentryErrno,
    },
}

impl<'a> GuestRpcMsg<'a> {
    /// Encodes `self` into a canonical little-endian binary frame reusing [`Put`].
    pub fn encode(&self, out: &mut GuardedVec<'_, u8>) -> Result<(), AllocFailure> {
        crate::append_record(out, |sink| Put::record(sink, |put| self.write_fields(put)))
    }

    fn write_fields(&self, put: &mut Put<'_, impl crate::RecordBytes>) {
        put.u32(RPC_WIRE_MAGIC);
        put.u16(RPC_PROTOCOL_VERSION);
        match self {
            GuestRpcMsg::MacroExpand(req) => {
                put.u8(1);
                put.u64(req.call_id.0);
                put.id(&req.step_key);
                put.id(&req.macro_id);
                put.str(req.macro_name.as_str(), "macro_name");
                put.bytes(req.input_tokens.as_slice(), "input_tokens");
                put.id(&req.cfg_digest);
            }
            GuestRpcMsg::SpawnTool(req) => {
                put.u8(2);
                put.u64(req.call_id.0);
                put.id(&req.step_key);
                put.str(req.program.as_str(), "program");
                put.raw32(&req.program_digest);
                put.count(req.args.len(), "args");
                for arg in req.args.iter() {
                    put.str(arg.as_str(), "args");
                }
                put.str(req.cwd.as_str(), "cwd");
                put.bytes(req.stdin.as_slice(), "stdin");
            }
            GuestRpcMsg::ResetEphemeral { step_key } => {
                put.u8(3);
                put.id(step_key);
            }
            GuestRpcMsg::MacroExpandReply {
                call_id,
                output_tokens,
                read_log_digest,
                output_digest,
            } => {
                put.u8(4);
                put.u64(call_id.0);
                put.bytes(output_tokens.as_slice(), "output_tokens");
                put.id(read_log_digest);
                put.id(output_digest);
            }
            GuestRpcMsg::SpawnToolReply {
                call_id,
                status,
                stdout,
                stderr,
                read_log_digest,
                output_digest,
            } => {
                put.u8(5);
                put.u64(call_id.0);
                match status {
                    Status::Code(code) => {
                        put.u8(1);
                        put.i32(*code);
                    }
                    Status::Signal(sig) => {
                        put.u8(2);
                        put.u8(*sig);
                    }
                }
                put.bytes(stdout.as_slice(), "stdout");
                put.bytes(stderr.as_slice(), "stderr");
                put.id(read_log_digest);
                put.id(output_digest);
            }
            GuestRpcMsg::ResetAck { invocation_seq, step_key } => {
                put.u8(6);
                put.u64(*invocation_seq);
                put.id(step_key);
            }
            GuestRpcMsg::Error { call_id, errno } => {
                put.u8(7);
                put.u64(call_id.0);
                put.u16(errno.to_u16());
            }
        }
    }

    /// Decodes a canonical [`GuestRpcMsg`] frame reusing [`Take`].
    pub fn decode<'b>(bytes: &[u8]) -> Result<GuestRpcMsg<'b>, Malformed> using alloc: Alloc<'b> {
        if bytes.len() > MAX_RPC_FRAME_BYTES {
            return Err(Malformed::NotCanonical { field: "rpc_frame" });
        }
        let mut take = Take::new(bytes);
        let magic = take.u32()?;
        if magic != RPC_WIRE_MAGIC {
            return Err(Malformed::Layout(u64::from(magic)));
        }
        let version = take.u16()?;
        if version != RPC_PROTOCOL_VERSION {
            return Err(Malformed::NotCanonical { field: "rpc_version" });
        }
        let msg = match take.u8()? {
            1 => {
                let call_id = RpcCallId(take.u64()?);
                let step_key = take.id()?;
                let macro_id = take.id()?;
                let macro_name = GuardedString::try_from_str(take.str("macro_name")?).map_err(Malformed::Allocation)?;
                let input_tokens = GuardedVec::try_from_slice(take.bytes()?).map_err(Malformed::Allocation)?;
                let cfg_digest = take.id()?;
                GuestRpcMsg::MacroExpand(MacroExpandRpc {
                    call_id,
                    step_key,
                    macro_id,
                    macro_name,
                    input_tokens,
                    cfg_digest,
                })
            }
            2 => {
                let call_id = RpcCallId(take.u64()?);
                let step_key = take.id()?;
                let program = GuardedString::try_from_str(take.str("program")?).map_err(Malformed::Allocation)?;
                let program_digest = take.array::<32>()?;
                let Ok(arg_count) = usize::try_from(take.count()?) else {
                    return Err(Malformed::NotCanonical { field: "args" });
                };
                if arg_count > MAX_EXEC_ARGS {
                    return Err(Malformed::NotCanonical { field: "args" });
                }
                let mut args = GuardedVec::new();
                args.try_reserve(arg_count).map_err(Malformed::Allocation)?;
                for _ in 0..arg_count {
                    args.push(GuardedString::try_from_str(take.str("args")?).map_err(Malformed::Allocation)?);
                }
                let cwd = GuardedString::try_from_str(take.str("cwd")?).map_err(Malformed::Allocation)?;
                let stdin = GuardedVec::try_from_slice(take.bytes()?).map_err(Malformed::Allocation)?;
                GuestRpcMsg::SpawnTool(SpawnToolRpc {
                    call_id,
                    step_key,
                    program,
                    program_digest,
                    args,
                    cwd,
                    stdin,
                })
            }
            3 => GuestRpcMsg::ResetEphemeral { step_key: take.id()? },
            4 => GuestRpcMsg::MacroExpandReply {
                call_id: RpcCallId(take.u64()?),
                output_tokens: GuardedVec::try_from_slice(take.bytes()?).map_err(Malformed::Allocation)?,
                read_log_digest: take.id()?,
                output_digest: take.id()?,
            },
            5 => {
                let call_id = RpcCallId(take.u64()?);
                let status = match take.u8()? {
                    1 => Status::Code(take.i32()?),
                    2 => Status::Signal(take.u8()?),
                    _ => return Err(Malformed::NotCanonical { field: "status" }),
                };
                let stdout = GuardedVec::try_from_slice(take.bytes()?).map_err(Malformed::Allocation)?;
                let stderr = GuardedVec::try_from_slice(take.bytes()?).map_err(Malformed::Allocation)?;
                let read_log_digest = take.id()?;
                let output_digest = take.id()?;
                GuestRpcMsg::SpawnToolReply {
                    call_id,
                    status,
                    stdout,
                    stderr,
                    read_log_digest,
                    output_digest,
                }
            }
            6 => GuestRpcMsg::ResetAck {
                invocation_seq: take.u64()?,
                step_key: take.id()?,
            },
            7 => {
                let call_id = RpcCallId(take.u64()?);
                let Some(errno) = SentryErrno::from_u16(take.u16()?) else {
                    return Err(Malformed::NotCanonical { field: "errno" });
                };
                GuestRpcMsg::Error { call_id, errno }
            }
            _ => return Err(Malformed::NotCanonical { field: "rpc_kind" }),
        };
        take.end()?;
        Ok(msg)
    }
}

/// Errors returned by [`RpcRing`] when a frame violates bounds or capacity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RpcRingError {
    FrameTooLarge { len: usize, max: usize },
    Full { needed: usize, available: usize },
    OutputBufferTooSmall { needed: usize, capacity: usize },
    CorruptHeader,
}

/// Zero-heap bounded circular byte ring over a caller-owned slice modeling the shared guest-RAM
/// RPC channel between a worker thread and its persistent micro-VM.
#[derive(Debug)]
pub struct RpcRing<'b> {
    buf: &'b mut [u8],
    head: usize,
    tail: usize,
    used: usize,
    frames_processed: u64,
}

impl<'b> RpcRing<'b> {
    pub fn new(buf: &'b mut [u8]) -> RpcRing<'b> {
        RpcRing { buf, head: 0, tail: 0, used: 0, frames_processed: 0 }
    }

    pub fn capacity(&self) -> usize {
        self.buf.len()
    }

    pub fn used_bytes(&self) -> usize {
        self.used
    }

    pub fn available_bytes(&self) -> usize {
        self.buf.len().saturating_sub(self.used)
    }

    pub fn frames_processed(&self) -> u64 {
        self.frames_processed
    }

    /// Pushes one length-prefixed frame (`u32` LE length + payload) into the ring without
    /// allocating.
    pub fn try_push_frame(&mut self, frame: &[u8]) -> Result<(), RpcRingError> {
        if frame.len() > MAX_RPC_FRAME_BYTES {
            return Err(RpcRingError::FrameTooLarge { len: frame.len(), max: MAX_RPC_FRAME_BYTES });
        }
        let Ok(len_u32) = u32::try_from(frame.len()) else {
            return Err(RpcRingError::FrameTooLarge { len: frame.len(), max: MAX_RPC_FRAME_BYTES });
        };
        let Some(needed) = frame.len().checked_add(4) else {
            return Err(RpcRingError::FrameTooLarge { len: frame.len(), max: MAX_RPC_FRAME_BYTES });
        };
        let available = self.available_bytes();
        if needed > available {
            return Err(RpcRingError::Full { needed, available });
        }
        let used = self.used.checked_add(needed).ok_or(RpcRingError::CorruptHeader)?;
        let payload = self.write_wrap(self.tail, &len_u32.to_le_bytes())?;
        self.tail = self.write_wrap(payload, frame)?;
        self.used = used;
        Ok(())
    }

    /// Pops the next frame into `out`, returning `Ok(Some(len))` or `Ok(None)` when empty.
    pub fn try_pop_frame(&mut self, out: &mut [u8]) -> Result<Option<usize>, RpcRingError> {
        if self.used == 0 {
            return Ok(None);
        }
        if self.used < 4 {
            return Err(RpcRingError::CorruptHeader);
        }
        let mut hdr = [0u8; 4];
        let payload = self.peek_wrap(self.head, &mut hdr)?;
        let Ok(frame_len) = usize::try_from(u32::from_le_bytes(hdr)) else {
            return Err(RpcRingError::CorruptHeader);
        };
        let Some(total) = frame_len.checked_add(4) else {
            return Err(RpcRingError::CorruptHeader);
        };
        if frame_len > MAX_RPC_FRAME_BYTES {
            return Err(RpcRingError::CorruptHeader);
        }
        let remaining = self.used.checked_sub(total).ok_or(RpcRingError::CorruptHeader)?;
        let capacity = out.len();
        let Some(dst) = out.get_mut(..frame_len) else {
            return Err(RpcRingError::OutputBufferTooSmall {
                needed: frame_len,
                capacity,
            });
        };
        self.head = self.peek_wrap(payload, dst)?;
        self.used = remaining;
        self.frames_processed = self.frames_processed.saturating_add(1);
        Ok(Some(frame_len))
    }

    // The ring can wrap at most once per transfer. Return the first segment's
    // end, the wrapped length and the cursor to commit after both copies.
    fn segments(&self, start: usize, len: usize) -> Result<(usize, usize, usize), RpcRingError> {
        let cap = self.buf.len();
        if start >= cap || len > cap {
            return Err(RpcRingError::CorruptHeader);
        }
        let first = cap.strict_sub(start).min(len);
        let end = start.strict_add(first);
        let rest = len.strict_sub(first);
        Ok((end, rest, if end == cap { rest } else { end }))
    }

    fn write_wrap(&mut self, start: usize, src: &[u8]) -> Result<usize, RpcRingError> {
        let (end, rest, next) = self.segments(start, src.len())?;
        let (first, wrapped) = src.split_at(end.strict_sub(start));
        self.buf.get_mut(start..end).ok_or(RpcRingError::CorruptHeader)?.copy_from_slice(first);
        self.buf.get_mut(..rest).ok_or(RpcRingError::CorruptHeader)?.copy_from_slice(wrapped);
        Ok(next)
    }

    fn peek_wrap(&self, start: usize, dst: &mut [u8]) -> Result<usize, RpcRingError> {
        let (end, rest, next) = self.segments(start, dst.len())?;
        let (first, wrapped) = dst.split_at_mut(end.strict_sub(start));
        first.copy_from_slice(self.buf.get(start..end).ok_or(RpcRingError::CorruptHeader)?);
        wrapped.copy_from_slice(self.buf.get(..rest).ok_or(RpcRingError::CorruptHeader)?);
        Ok(next)
    }
}

// ---------------------------------------------------------------------------
// DeterministicSentry State Machine
// ---------------------------------------------------------------------------

/// Initialization options for [`DeterministicSentry::new`].
#[derive(Clone, Copy, Debug)]
pub struct SentryOpts<'o, 'a> {
    pub step_key: ContentId,
    pub personality: Personality,
    pub machine: Machine,
    pub cwd: &'o str,
    pub env: &'o [(&'o str, &'o str)],
    pub host_mounts: &'o [HostMountEntry<'o>],
    pub alloc: Alloc<'a>,
}

/// Typed initialization failure for [`DeterministicSentry`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SentryInitError {
    InvalidMachine,
    InvalidRequest { field: &'static str },
    InvalidEnvironment,
    MountFileTooLarge,
    InvalidCwd,
    InvalidMountPath,
    DuplicateMountPath,
    FixedEnvOverride { name: &'static str },
    TooManyMountEntries,
}

/// Summary returned by [`DeterministicSentry::reset_ephemeral_state`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EphemeralResetSummary {
    pub invocation_seq: u64,
    pub step_key: ContentId,
    pub cleared_tmp_entries: usize,
    pub cleared_read_log_entries: usize,
    pub closed_fds: usize,
}

/// An open descriptor inside the Sentry's virtual descriptor table.
#[derive(Clone, Debug, PartialEq, Eq)]
struct OpenFdEntry<'a> {
    fd: VirtualFd,
    path: GuardedString<'a>,
    mount: MountRoot,
    write_offset: Option<usize>,
}

/// Unified `#![no_std]` `#![forbid(unsafe_code)]` `#![blaze::sans_io]` deterministic Sentry core.
///
/// One instance can execute either a single `SpawnRequest` or serve `1,000+` persistent pooled
/// proc-macro / `Command::new` invocations by calling [`DeterministicSentry::reset_ephemeral_state`]
/// between invocations.
#[derive(Debug)]
pub struct DeterministicSentry<'a> {
    alloc: Alloc<'a>,
    step_key: ContentId,
    personality: Personality,
    machine: Machine,
    cwd: GuardedString<'a>,
    env: GuardedVec<'a, (GuardedString<'a>, GuardedString<'a>)>,
    /// Canonical sorted read-only nodes (`/package`, `/workspace`), immutable across resets.
    ro_nodes: GuardedVec<'a, VfsNode<'a>>,
    /// Initial seeded `/out` baseline restored on `reset_ephemeral_state`.
    out_baseline: GuardedVec<'a, VfsNode<'a>>,
    /// Active mutable `/out` nodes for the current invocation.
    out_nodes: GuardedVec<'a, VfsNode<'a>>,
    /// Active mutable `/tmp` nodes (wiped completely on `reset_ephemeral_state`).
    tmp_nodes: GuardedVec<'a, VfsNode<'a>>,
    /// Next synthetic inode number for dynamically created `/out` or `/tmp` nodes.
    ephemeral_inode_base: u64,
    next_ephemeral_inode: u64,
    /// Virtual clock tick counter (`ns = step_tick * VIRTUAL_NS_PER_STEP`).
    step_tick: u64,
    /// Monotonic BLAKE3 PRNG block counter (reset to 0 on `reset_ephemeral_state`).
    prng_counter: u64,
    /// Open guest file descriptors for the current invocation.
    open_fds: GuardedVec<'a, OpenFdEntry<'a>>,
    next_fd: u32,
    /// Exact Rule-21 dependency read log for the current invocation.
    read_log: ReadLog<'a>,
    /// Count of security/policy refusals in the current invocation.
    refusal_count: u64,
    /// Total invocations served by this pooled micro-VM instance (host-side metric only).
    invocation_seq: u64,
}

impl<'a> DeterministicSentry<'a> {
    /// Builds a deterministic Sentry from [`SentryOpts`], canonicalizing and sorting all mounted
    /// entries while stripping every host inode, host mtime, host path, and host ordering.
    pub fn new(opts: SentryOpts<'_, 'a>) -> Result<DeterministicSentry<'a>, SentryInitError> {
        with alloc = opts.alloc { Self::initialize(opts) }
    }

    fn initialize(opts: SentryOpts<'_, 'a>) -> Result<Self, SentryInitError> using alloc: Alloc<'a> {
        if guest_page_mask(opts.machine).is_err() {
            return Err(SentryInitError::InvalidMachine);
        }
        if !crate::guest_path_ok(opts.cwd) {
            return Err(SentryInitError::InvalidCwd);
        }
        if opts.env.len() > MAX_EXEC_ARGS {
            return Err(SentryInitError::InvalidEnvironment);
        }
        let Ok(resolved_cwd) = resolve_guest_path("/", opts.cwd) else {
            return Err(SentryInitError::InvalidCwd);
        };

        // Merge caller env with the 5 enforced fixed env entries, refusing overrides.
        let mut env: GuardedVec<'a, (GuardedString<'a>, GuardedString<'a>)> = GuardedVec::new();
        for &(name, val) in opts.env {
            if name.len() >= MAX_PATH_LEN || val.len() >= MAX_PATH_LEN
                || !crate::request::valid_env_entry(name, val)
            {
                return Err(SentryInitError::InvalidEnvironment);
            }
            for &(fixed_name, fixed_val) in sentry_fixed_env().iter() {
                if name == fixed_name && val != fixed_val {
                    return Err(SentryInitError::FixedEnvOverride { name: fixed_name });
                }
            }
            env.push((GuardedString::from_str(name), GuardedString::from_str(val)));
        }
        env.as_mut_slice().sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
        let supplied = env.len();
        env.dedup_by(|a, b| a.0.as_str() == b.0.as_str());
        if env.len() != supplied {
            return Err(SentryInitError::InvalidEnvironment);
        }
        for (fixed_name, fixed_val) in sentry_fixed_env() {
            match env.as_slice().binary_search_by(|(k, _)| k.as_str().cmp(fixed_name)) {
                Ok(_) => {} // All supplied fixed values were checked before insertion.
                Err(at) => {
                    if env.insert_shift(
                        at,
                        (
                            GuardedString::from_str(fixed_name),
                            GuardedString::from_str(fixed_val),
                        ),
                    ).is_err() {
                        return Err(SentryInitError::InvalidEnvironment);
                    }
                }
            }
        }

        if env.len() > MAX_EXEC_ARGS {
            return Err(SentryInitError::InvalidEnvironment);
        }
        // Ingest mounted entries while discarding ALL host metadata & host ordering.
        let mut ro_raw = GuardedVec::new();
        let mut out_raw = GuardedVec::new();
        let mut tmp_raw = GuardedVec::new();

        for entry in opts.host_mounts {
            if entry.kind == VirtualNodeKind::Dir && !entry.bytes.is_empty() {
                return Err(SentryInitError::InvalidMountPath);
            }
            if entry.bytes.len() > CowVfs::MAX_FILE_BYTES {
                return Err(SentryInitError::MountFileTooLarge);
            }
            let Ok(resolved) = resolve_guest_path("/", entry.guest_path) else {
                return Err(SentryInitError::InvalidMountPath);
            };
            // Skip explicit mount root itself (handled by MountRoot::root_inode).
            if resolved.canonical.as_str() == resolved.mount.prefix() {
                if entry.kind != VirtualNodeKind::Dir {
                    return Err(SentryInitError::InvalidMountPath);
                }
                continue;
            }
            let target = match resolved.mount {
                MountRoot::Package | MountRoot::Workspace => &mut ro_raw,
                MountRoot::Out => &mut out_raw,
                MountRoot::Tmp => &mut tmp_raw,
            };
            // Reserve the leaf after counting all synthesized directories.
            push_parent_dirs(resolved.canonical.as_str(), resolved.mount.prefix(), target)?;
            if target.len() >= MAX_VFS_ENTRIES {
                return Err(SentryInitError::TooManyMountEntries);
            }
            let bytes = match entry.kind {
                VirtualNodeKind::File => GuardedVec::from_slice(entry.bytes),
                VirtualNodeKind::Dir => GuardedVec::new(),
            };
            target.push((resolved.canonical, entry.kind, bytes));
        }

        // Canonical sort, dedup synthesized dirs, reject conflicting duplicates, and assign
        // deterministic synthetic inodes `5..=N` strictly from sorted order.
        let (ro_nodes, next_after_ro) = finalize_mount_nodes(ro_raw, 5)?;
        let (out_baseline, next_after_out) = finalize_mount_nodes(out_raw, next_after_ro)?;
        let (tmp_nodes, next_after_tmp) = finalize_mount_nodes(tmp_raw, next_after_out)?;

        let cwd = resolved_cwd.canonical.as_str();
        if cwd != resolved_cwd.mount.prefix() {
            let nodes = match resolved_cwd.mount {
                MountRoot::Out => &out_baseline,
                MountRoot::Tmp => &tmp_nodes,
                MountRoot::Package | MountRoot::Workspace => &ro_nodes,
            };
            let Ok(at) = nodes.as_slice().binary_search_by(|node| node.path.as_str().cmp(cwd)) else {
                return Err(SentryInitError::InvalidCwd);
            };
            if nodes.get(at).map(|node| node.kind) != Some(VirtualNodeKind::Dir) {
                return Err(SentryInitError::InvalidCwd);
            }
        }
        let out_nodes = out_baseline.clone();
        Ok(DeterministicSentry {
            alloc,
            step_key: opts.step_key,
            personality: opts.personality,
            machine: opts.machine,
            cwd: resolved_cwd.canonical,
            env,
            ro_nodes,
            out_baseline,
            out_nodes,
            tmp_nodes,
            ephemeral_inode_base: next_after_out,
            next_ephemeral_inode: next_after_tmp,
            step_tick: 0,
            prng_counter: 0,
            open_fds: GuardedVec::new(),
            next_fd: FIRST_GUEST_FD,
            read_log: ReadLog::new(alloc),
            refusal_count: 0,
            invocation_seq: 0,
        })
    }

    /// Builds a [`DeterministicSentry`] directly from an existing canonical [`SpawnRequest`],
    /// inheriting its `step`, `personality`, `machine`, `cwd`, and `env` with zero duplication.
    pub fn from_request(
        request: &SpawnRequest,
        host_mounts: &[HostMountEntry<'_>],
    ) -> Result<DeterministicSentry<'a>, SentryInitError> using alloc: Alloc<'a> {
        if request.env.len() > MAX_EXEC_ARGS {
            return Err(SentryInitError::InvalidEnvironment);
        }
        if let Some((field, _)) = request.ill_formed_path() {
            return Err(SentryInitError::InvalidRequest { field });
        }
        if !crate::request::valid_tool_name(request.program.name.as_str())
            || request.program.guest_path.as_str().len() >= MAX_PATH_LEN
        {
            return Err(SentryInitError::InvalidRequest { field: "program" });
        }
        if request.tools.iter().any(|tool| {
            !crate::request::valid_tool_name(tool.name.as_str())
                || tool.guest_path.as_str().len() >= MAX_PATH_LEN
        }) {
            return Err(SentryInitError::InvalidRequest { field: "tools" });
        }
        if request.args.len() > MAX_EXEC_ARGS
            || request.args.iter().any(|arg| arg.as_str().contains('\0'))
        {
            return Err(SentryInitError::InvalidRequest { field: "args" });
        }
        let grant = alloc;
        let mut env_pairs = LinearGuard::new(
            Vec::<(&str, &str)>::with_capacity(request.env.len()),
            |pairs| pairs.drop_with(grant),
        );
        for (k, v) in request.env.iter() {
            env_pairs.push((k.as_str(), v.as_str()));
        }
        Self::initialize(SentryOpts {
            step_key: request.step,
            personality: request.personality,
            machine: request.machine,
            cwd: request.cwd.as_str(),
            env: env_pairs.as_slice(),
            host_mounts,
            alloc,
        })
    }

    pub fn step_key(&self) -> ContentId {
        self.step_key
    }

    pub fn personality(&self) -> Personality {
        self.personality
    }

    pub fn machine(&self) -> Machine {
        self.machine
    }

    pub fn cwd(&self) -> &str {
        self.cwd.as_str()
    }

    pub fn step_tick(&self) -> u64 {
        self.step_tick
    }

    pub fn prng_counter(&self) -> u64 {
        self.prng_counter
    }

    pub fn refusal_count(&self) -> u64 {
        self.refusal_count
    }

    pub fn invocation_seq(&self) -> u64 {
        self.invocation_seq
    }

    pub fn read_log(&self) -> &ReadLog<'a> {
        &self.read_log
    }

    /// Resets all per-invocation ephemeral state cleanly so a single booted persistent worker
    /// micro-VM can execute `1,000+` back-to-back proc-macro or `Command::new` invocations with
    /// zero cross-call state bleed:
    /// - Re-seeds `step_key`
    /// - Resets virtual clock (`step_tick = 0`, `SOURCE_DATE_EPOCH = 0`)
    /// - Resets BLAKE3 counter-mode PRNG (`prng_counter = 0`)
    /// - Wipes virtual `/tmp` completely and restores `/out` to its clean initial baseline
    /// - Clears open guest FDs, `ReadLog`, and refusal counters
    pub fn reset_ephemeral_state(&mut self, step_key: ContentId) -> EphemeralResetSummary {
        let cleared_tmp_entries = self.tmp_nodes.len();
        let cleared_read_log_entries = self.read_log.len();
        let closed_fds = self.open_fds.len();

        self.step_key = step_key;
        self.step_tick = 0;
        self.prng_counter = 0;
        self.tmp_nodes.clear();
        self.out_nodes = self.out_baseline.clone();
        self.next_ephemeral_inode = self.ephemeral_inode_base;
        self.open_fds.clear();
        self.next_fd = FIRST_GUEST_FD;
        self.read_log.clear();
        self.refusal_count = 0;
        self.invocation_seq = self.invocation_seq.saturating_add(1);

        EphemeralResetSummary {
            invocation_seq: self.invocation_seq,
            step_key,
            cleared_tmp_entries,
            cleared_read_log_entries,
            closed_fds,
        }
    }

    /// Deterministic virtual syscall / `hvc` trap handler.
    pub fn handle_trap(&mut self, event: TrapEvent<'_>) -> TrapReply<'a> {
        with alloc = self.alloc { self.dispatch_trap(event) }
    }

    fn dispatch_trap(&mut self, event: TrapEvent<'_>) -> TrapReply<'a> using alloc: Alloc<'a> {
        match event {
            TrapEvent::ClockGettime { clock_id: _ } => {
                let tick = self.step_tick;
                self.step_tick = self.step_tick.saturating_add(1);
                let total_ns = tick.saturating_mul(VIRTUAL_NS_PER_STEP);
                let sec = SOURCE_DATE_EPOCH_SECS.saturating_add(total_ns / 1_000_000_000);
                let nsec = total_ns % 1_000_000_000;
                TrapReply::Time { sec, nsec }
            }
            TrapEvent::VirtualCounter => {
                let tick = self.step_tick;
                self.step_tick = self.step_tick.saturating_add(1);
                let cntvct = tick.saturating_mul(VIRTUAL_COUNTER_TICKS_PER_STEP);
                TrapReply::Counter { cntvct, cntfrq: VIRTUAL_COUNTER_FREQ_HZ }
            }
            TrapEvent::GetRandom { len } => match self.handle_get_random(len) {
                Ok(bytes) => TrapReply::Random(bytes),
                Err(errno) => TrapReply::Errno(errno),
            },
            TrapEvent::OpenAt { path, mode } => self.handle_open_at(path, mode),
            TrapEvent::WriteFile { path, data } => self.handle_write_file(path, data),
            TrapEvent::WriteFd { fd, data } => self.handle_write_fd(fd, data),
            TrapEvent::CloseFd { fd } => self.handle_close_fd(fd),
            TrapEvent::Stat { path } => self.handle_stat(path),
            TrapEvent::ReadDir { path } => self.handle_readdir(path),
            TrapEvent::ReadDirRaw { path, host_entries } => {
                self.handle_readdir_raw(path, host_entries)
            }
            TrapEvent::Uname => TrapReply::Uname(UnameInfo {
                sysname: GUEST_UNAME_SYSNAME,
                nodename: GUEST_UNAME_NODENAME,
                release: GUEST_UNAME_RELEASE,
                version: GUEST_UNAME_VERSION,
                machine: GUEST_UNAME_MACHINE,
            }),
            TrapEvent::GetPid => TrapReply::Pid(GUEST_PID),
            TrapEvent::GetTid => TrapReply::Tid(GUEST_TID),
            TrapEvent::SysInfo => TrapReply::SysInfo(SysInfoReply {
                cpus: self.machine.cpus,
                page_size: self.machine.page,
                total_ram: self.machine.memory,
                uptime_secs: 0,
                procs: 1,
            }),
            TrapEvent::Socket { .. } | TrapEvent::Connect { .. } => {
                self.refusal_count = self.refusal_count.saturating_add(1);
                TrapReply::Errno(SentryErrno::EPERM)
            }
            TrapEvent::FixedEnv => TrapReply::FixedEnv(FixedEnvTable {
                entries: sentry_fixed_env(),
            }),
            TrapEvent::GetEnv { name } => self.handle_get_env(name),
        }
    }

    /// Executes one persistent pooled RPC message (`MacroExpandRpc`, `SpawnToolRpc`, or
    /// `ResetEphemeral`), resetting ephemeral state cleanly before each invocation.
    pub fn handle_rpc(&mut self, msg: &GuestRpcMsg<'_>) -> GuestRpcMsg<'a> {
        with alloc = self.alloc { self.dispatch_rpc(msg) }
    }

    fn dispatch_rpc(&mut self, msg: &GuestRpcMsg<'_>) -> GuestRpcMsg<'a> using alloc: Alloc<'a> {
        match msg {
            GuestRpcMsg::ResetEphemeral { step_key } => {
                let summary = self.reset_ephemeral_state(*step_key);
                GuestRpcMsg::ResetAck {
                    invocation_seq: summary.invocation_seq,
                    step_key: summary.step_key,
                }
            }
            GuestRpcMsg::MacroExpand(req) => {
                self.reset_ephemeral_state(req.step_key);
                // Deterministic expansion token synthesis bound strictly to macro identity,
                // input tokens, cfg, virtual step clock, and PRNG draw.
                let _ = self.dispatch_trap(TrapEvent::ClockGettime {
                    clock_id: VirtualClockId::Monotonic,
                });
                let rand_bytes = match self.handle_get_random(16) {
                    Ok(bytes) => bytes,
                    Err(errno) => return GuestRpcMsg::Error { call_id: req.call_id, errno },
                };
                let mut h = Hasher::new(MACRO_EXPAND_DOMAIN);
                h.id(&req.step_key);
                h.id(&req.macro_id);
                h.part(req.macro_name.as_str().as_bytes());
                h.part(req.input_tokens.as_slice());
                h.id(&req.cfg_digest);
                h.part(rand_bytes.as_slice());
                let digest = h.finish();
                let output_tokens = GuardedVec::from_slice(&digest.0);
                if let TrapReply::Errno(errno) = self.dispatch_trap(TrapEvent::WriteFile {
                    path: "/out/macro_tokens.bin",
                    data: output_tokens.as_slice(),
                }) {
                    return GuestRpcMsg::Error { call_id: req.call_id, errno };
                }
                let Ok(read_log_digest) = self.read_log.digest() else {
                    return GuestRpcMsg::Error { call_id: req.call_id, errno: SentryErrno::ENOSPC };
                };
                let output_digest = self.output_digest(self.alloc);
                GuestRpcMsg::MacroExpandReply {
                    call_id: req.call_id,
                    output_tokens,
                    read_log_digest,
                    output_digest,
                }
            }
            GuestRpcMsg::SpawnTool(req) => {
                self.reset_ephemeral_state(req.step_key);
                // Validate tool cwd and program path strictly inside guest mount rules.
                if !crate::guest_path_ok(req.cwd.as_str())
                    || req.args.len() > MAX_EXEC_ARGS
                    || req.args.iter().any(|arg| arg.as_str().contains('\0'))
                {
                    self.refusal_count = self.refusal_count.saturating_add(1);
                    return GuestRpcMsg::Error { call_id: req.call_id, errno: SentryErrno::EINVAL };
                }
                if let Err(errno) = resolve_guest_path("/", req.cwd.as_str()) {
                    self.refusal_count = self.refusal_count.saturating_add(1);
                    return GuestRpcMsg::Error { call_id: req.call_id, errno };
                }
                if !crate::guest_path_ok(req.program.as_str()) || req.program.as_str().len() >= MAX_PATH_LEN {
                    self.refusal_count = self.refusal_count.saturating_add(1);
                    return GuestRpcMsg::Error { call_id: req.call_id, errno: SentryErrno::EACCES };
                }
                let _ = self.dispatch_trap(TrapEvent::ClockGettime {
                    clock_id: VirtualClockId::Realtime,
                });
                let mut h = Hasher::new(SPAWN_TOOL_DOMAIN);
                h.id(&req.step_key);
                h.part(req.program.as_str().as_bytes());
                h.update(&req.program_digest);
                for arg in req.args.iter() {
                    h.part(arg.as_str().as_bytes());
                }
                h.part(req.cwd.as_str().as_bytes());
                h.part(req.stdin.as_slice());
                let digest = h.finish();
                let stdout = GuardedVec::from_slice(&digest.0);
                let stderr = GuardedVec::new();
                if let TrapReply::Errno(errno) = self.dispatch_trap(TrapEvent::WriteFile {
                    path: "/out/tool_stdout.bin",
                    data: stdout.as_slice(),
                }) {
                    return GuestRpcMsg::Error { call_id: req.call_id, errno };
                }
                let Ok(read_log_digest) = self.read_log.digest() else {
                    return GuestRpcMsg::Error { call_id: req.call_id, errno: SentryErrno::ENOSPC };
                };
                let output_digest = self.output_digest(self.alloc);
                GuestRpcMsg::SpawnToolReply {
                    call_id: req.call_id,
                    status: Status::Code(0),
                    stdout,
                    stderr,
                    read_log_digest,
                    output_digest,
                }
            }
            GuestRpcMsg::MacroExpandReply { call_id, .. }
            | GuestRpcMsg::SpawnToolReply { call_id, .. }
            | GuestRpcMsg::Error { call_id, .. } => {
                self.refusal_count = self.refusal_count.saturating_add(1);
                GuestRpcMsg::Error { call_id: *call_id, errno: SentryErrno::EINVAL }
            }
            GuestRpcMsg::ResetAck { .. } => {
                self.refusal_count = self.refusal_count.saturating_add(1);
                GuestRpcMsg::Error { call_id: RpcCallId(0), errno: SentryErrno::EINVAL }
            }
        }
    }

    /// Collects all files currently written under `/out` in canonical path-sorted order for
    /// [`crate::SpawnAnswer::written`].
    pub fn collect_written(&self) -> Result<Vec<Written>, AllocFailure> using alloc: Alloc<'_> {
        let mut written = LinearGuard::new(Vec::new(), move |v: Vec<Written>| {
            v.drop_with_alloc_elems(alloc);
        });
        for node in self.out_nodes.iter() {
            if node.kind == VirtualNodeKind::File {
                written.try_reserve(1)?;
                let path = LinearGuard::new(String::try_from_str(node.path.as_str())?, move |s: String| s.drop_with(alloc));
                let bytes = Vec::try_from_slice(node.bytes.as_slice())?;
                written.push(Written { path: LinearGuard::dismiss(path), bytes: Some(bytes) });
            }
        }
        Ok(LinearGuard::dismiss(written))
    }

    /// Canonical BLAKE3 digest over all files currently written under `/out`.
    pub fn output_digest(&self, _alloc: Alloc<'_>) -> ContentId {
        let mut hasher = Hasher::new(OUTPUTS_DOMAIN);
        let mut file_count: u64 = 0;
        for node in self.out_nodes.iter() {
            if node.kind == VirtualNodeKind::File {
                file_count = file_count.saturating_add(1);
            }
        }
        hasher.update(&file_count.to_le_bytes());
        for node in self.out_nodes.iter() {
            if node.kind == VirtualNodeKind::File {
                hasher.part(node.path.as_str().as_bytes());
                hasher.id(&file_digest(node.bytes.as_slice()));
            }
        }
        hasher.finish()
    }

    // --- Internal Trap Implementations -------------------------------------

    fn handle_get_random(&mut self, len: u16) -> Result<GuardedVec<'a, u8>, SentryErrno> using alloc: Alloc<'a> {
        if len > MAX_GETRANDOM_LEN {
            self.refusal_count = self.refusal_count.saturating_add(1);
            return Err(SentryErrno::EINVAL);
        }
        let target = usize::from(len);
        let mut out = GuardedVec::with_capacity(target)?;
        while out.len() < target {
            let ctr = self.prng_counter;
            self.prng_counter = ctr.checked_add(1).ok_or(SentryErrno::ENOSPC)?;
            let block = ContentId::keyed_of(&self.step_key.0, PRNG_DOMAIN, &ctr.to_le_bytes());
            let need = target.strict_sub(out.len());
            let take = need.min(block.0.len());
            out.try_extend_from_slice(block.0.get(..take).ok_or(SentryErrno::EINVAL)?)?;
        }
        Ok(out)
    }

    fn handle_open_at(&mut self, raw_path: &str, mode: OpenMode) -> TrapReply<'a> using alloc: Alloc<'a> {
        let is_write = matches!(mode, OpenMode::WriteCreate | OpenMode::WriteTruncate);
        let resolved = match resolve_guest_path(self.cwd.as_str(), raw_path) {
            Ok(r) => r,
            Err(errno) => {
                if is_write {
                    self.refusal_count = self.refusal_count.saturating_add(1);
                    return TrapReply::Errno(SentryErrno::EACCES);
                }
                if errno == SentryErrno::ENOENT {
                    if let Err(e) = self.read_log.record_miss(raw_path) {
                        return TrapReply::Errno(e);
                    }
                } else {
                    self.refusal_count = self.refusal_count.saturating_add(1);
                }
                return TrapReply::Errno(errno);
            }
        };

        if is_write && resolved.mount.access() == MountAccess::ReadOnly {
            self.refusal_count = self.refusal_count.saturating_add(1);
            return TrapReply::Errno(SentryErrno::EACCES);
        }

        if self.open_fds.len() >= MAX_OPEN_FDS {
            return TrapReply::Errno(SentryErrno::EMFILE);
        }

        if is_write {
            if resolved.canonical.as_str() == resolved.mount.prefix() {
                return TrapReply::Errno(SentryErrno::EISDIR);
            }
            let (inode, size) = match self.upsert_writable_file(
                resolved.mount,
                resolved.canonical.as_str(),
                &[],
                matches!(mode, OpenMode::WriteTruncate),
            ) {
                Ok(metadata) => metadata,
                Err(errno) => return TrapReply::Errno(errno),
            };
            let fd = self.alloc_fd(resolved.canonical, resolved.mount, true);
            return TrapReply::Opened {
                fd,
                inode,
                kind: VirtualNodeKind::File,
                size,
                content: None,
            };
        }

        // Read-only open.
        if resolved.canonical.as_str() == resolved.mount.prefix() {
            if let Err(e) = self.read_log.record_read(resolved.canonical.as_str(), dir_digest()) {
                return TrapReply::Errno(e);
            }
            let fd = self.alloc_fd(resolved.canonical, resolved.mount, false);
            return TrapReply::Opened {
                fd,
                inode: resolved.mount.root_inode(),
                kind: VirtualNodeKind::Dir,
                size: 0,
                content: None,
            };
        }

        let Some((inode, kind, bytes)) =
            self.lookup_node_snapshot(resolved.mount, resolved.canonical.as_str())
        else {
            if let Err(e) = self.read_log.record_miss(resolved.canonical.as_str()) {
                return TrapReply::Errno(e);
            }
            return TrapReply::Errno(SentryErrno::ENOENT);
        };

        let digest = match kind {
            VirtualNodeKind::File => file_digest(bytes.as_slice()),
            VirtualNodeKind::Dir => dir_digest(),
        };
        if let Err(e) = self.read_log.record_read(resolved.canonical.as_str(), digest) {
            return TrapReply::Errno(e);
        }
        let size = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        let content = match kind {
            VirtualNodeKind::File => Some(bytes),
            VirtualNodeKind::Dir => None,
        };
        let fd = self.alloc_fd(resolved.canonical, resolved.mount, false);
        TrapReply::Opened { fd, inode, kind, size, content }
    }

    fn handle_write_file(&mut self, raw_path: &str, data: &[u8]) -> TrapReply<'a> using alloc: Alloc<'a> {
        let resolved = match resolve_guest_path(self.cwd.as_str(), raw_path) {
            Ok(r) => r,
            Err(_) => {
                self.refusal_count = self.refusal_count.saturating_add(1);
                return TrapReply::Errno(SentryErrno::EACCES);
            }
        };
        if resolved.mount.access() != MountAccess::ReadWrite {
            self.refusal_count = self.refusal_count.saturating_add(1);
            return TrapReply::Errno(SentryErrno::EACCES);
        }
        if resolved.canonical.as_str() == resolved.mount.prefix() {
            return TrapReply::Errno(SentryErrno::EISDIR);
        }
        match self.upsert_writable_file(resolved.mount, resolved.canonical.as_str(), data, true) {
            Ok((inode, _)) => TrapReply::WrittenBytes {
                bytes_written: u64::try_from(data.len()).unwrap_or(u64::MAX),
                inode,
            },
            Err(errno) => TrapReply::Errno(errno),
        }
    }

    fn handle_write_fd(&mut self, fd: VirtualFd, data: &[u8]) -> TrapReply<'a> {
        let Some(entry) = self.open_fds.iter_mut().find(|entry| entry.fd == fd) else {
            return TrapReply::Errno(SentryErrno::EBADF);
        };
        let Some(start) = entry.write_offset else {
            self.refusal_count = self.refusal_count.saturating_add(1);
            return TrapReply::Errno(SentryErrno::EACCES);
        };
        let nodes = match entry.mount {
            MountRoot::Out => &mut self.out_nodes,
            MountRoot::Tmp => &mut self.tmp_nodes,
            MountRoot::Package | MountRoot::Workspace => return TrapReply::Errno(SentryErrno::EACCES),
        };
        let Ok(at) = nodes.as_slice().binary_search_by(|n| n.path.as_str().cmp(entry.path.as_str())) else {
            return TrapReply::Errno(SentryErrno::ENOENT);
        };
        let Some(node) = nodes.as_mut_slice().get_mut(at) else {
            return TrapReply::Errno(SentryErrno::ENOENT);
        };
        let Some(end) = start.checked_add(data.len()) else {
            return TrapReply::Errno(SentryErrno::ENOSPC);
        };
        if end > CowVfs::MAX_FILE_BYTES {
            return TrapReply::Errno(SentryErrno::ENOSPC);
        }
        if !data.is_empty() {
            if end > node.bytes.len() && node.bytes.resize(end, 0).is_err() {
                return TrapReply::Errno(SentryErrno::ENOSPC);
            }
            let Some(dst) = node.bytes.as_mut_slice().get_mut(start..end) else {
                return TrapReply::Errno(SentryErrno::ENOSPC);
            };
            dst.copy_from_slice(data);
            entry.write_offset = Some(end);
        }
        TrapReply::WrittenBytes {
            bytes_written: u64::try_from(data.len()).unwrap_or(u64::MAX),
            inode: node.inode,
        }
    }

    fn handle_close_fd(&mut self, fd: VirtualFd) -> TrapReply<'a> {
        let Some(idx) = self.open_fds.iter().position(|entry| entry.fd == fd) else {
            return TrapReply::Errno(SentryErrno::EBADF);
        };
        match self.open_fds.remove_shift(idx) {
            Some(_) => TrapReply::Closed,
            None => TrapReply::Errno(SentryErrno::EBADF),
        }
    }

    fn handle_stat(&mut self, raw_path: &str) -> TrapReply<'a> using alloc: Alloc<'a> {
        let resolved = match resolve_guest_path(self.cwd.as_str(), raw_path) {
            Ok(r) => r,
            Err(errno) => {
                if errno == SentryErrno::ENOENT {
                    if let Err(e) = self.read_log.record_miss(raw_path) {
                        return TrapReply::Errno(e);
                    }
                } else {
                    self.refusal_count = self.refusal_count.saturating_add(1);
                }
                return TrapReply::Errno(errno);
            }
        };

        if resolved.canonical.as_str() == resolved.mount.prefix() {
            if let Err(e) = self.read_log.record_read(resolved.canonical.as_str(), dir_digest()) {
                return TrapReply::Errno(e);
            }
            return TrapReply::Stat(VirtualStat {
                inode: resolved.mount.root_inode(),
                kind: VirtualNodeKind::Dir,
                size: 0,
                mode: VirtualNodeKind::Dir.posix_mode(),
                mtime_ns: GUEST_FIXED_MTIME_NS,
                uid: GUEST_UID,
                gid: GUEST_GID,
                dev: GUEST_DEV,
            });
        }

        let Some((inode, kind, bytes)) =
            self.lookup_node_snapshot(resolved.mount, resolved.canonical.as_str())
        else {
            if let Err(e) = self.read_log.record_miss(resolved.canonical.as_str()) {
                return TrapReply::Errno(e);
            }
            return TrapReply::Errno(SentryErrno::ENOENT);
        };

        let digest = match kind {
            VirtualNodeKind::File => file_digest(bytes.as_slice()),
            VirtualNodeKind::Dir => dir_digest(),
        };
        if let Err(e) = self.read_log.record_read(resolved.canonical.as_str(), digest) {
            return TrapReply::Errno(e);
        }
        TrapReply::Stat(VirtualStat {
            inode,
            kind,
            size: u64::try_from(bytes.len()).unwrap_or(u64::MAX),
            mode: kind.posix_mode(),
            mtime_ns: GUEST_FIXED_MTIME_NS,
            uid: GUEST_UID,
            gid: GUEST_GID,
            dev: GUEST_DEV,
        })
    }

    fn handle_readdir(&mut self, raw_path: &str) -> TrapReply<'a> using alloc: Alloc<'a> {
        let resolved = match resolve_guest_path(self.cwd.as_str(), raw_path) {
            Ok(r) => r,
            Err(errno) => {
                if errno == SentryErrno::ENOENT {
                    if let Err(e) = self.read_log.record_miss(raw_path) {
                        return TrapReply::Errno(e);
                    }
                } else {
                    self.refusal_count = self.refusal_count.saturating_add(1);
                }
                return TrapReply::Errno(errno);
            }
        };

        let dir_path = resolved.canonical.as_str();
        let is_mount_root = dir_path == resolved.mount.prefix();
        if !is_mount_root {
            let nodes = self.nodes_for_mount(resolved.mount);
            match nodes.binary_search_by(|n| n.path.as_str().cmp(dir_path)) {
                Ok(at) => {
                    if nodes.get(at).map(|node| node.kind) != Some(VirtualNodeKind::Dir) {
                        return TrapReply::Errno(SentryErrno::ENOTDIR);
                    }
                }
                Err(_) => {
                    if let Err(e) = self.read_log.record_miss(dir_path) {
                        return TrapReply::Errno(e);
                    }
                    return TrapReply::Errno(SentryErrno::ENOENT);
                }
            }
        }

        let mut entries: GuardedVec<'a, VirtualDirEntry<'a>> = GuardedVec::new();
        let nodes = self.nodes_for_mount(resolved.mount);
        for node in nodes.iter() {
            if let Some(child_name) = direct_child_name(dir_path, node.path.as_str()) {
                entries.push(VirtualDirEntry {
                    name: GuardedString::from_str(child_name),
                    kind: node.kind,
                    inode: node.inode,
                    mtime_ns: GUEST_FIXED_MTIME_NS,
                });
            }
        }
        entries.as_mut_slice().sort_unstable_by(|a, b| a.name.as_str().cmp(b.name.as_str()));

        let list_digest = compute_readdir_digest(entries.as_slice());
        if let Err(e) = self.read_log.record_list(dir_path, list_digest) {
            return TrapReply::Errno(e);
        }
        TrapReply::DirEntries(entries)
    }

    fn handle_readdir_raw(
        &mut self,
        raw_path: &str,
        host_entries: &[HostDirEntry<'_>],
    ) -> TrapReply<'a> using alloc: Alloc<'a> {
        let resolved = match resolve_guest_path(self.cwd.as_str(), raw_path) {
            Ok(r) => r,
            Err(errno) => {
                if errno == SentryErrno::ENOENT {
                    if let Err(e) = self.read_log.record_miss(raw_path) {
                        return TrapReply::Errno(e);
                    }
                } else {
                    self.refusal_count = self.refusal_count.saturating_add(1);
                }
                return TrapReply::Errno(errno);
            }
        };

        if host_entries.len() > MAX_VFS_ENTRIES {
            return TrapReply::Errno(SentryErrno::ENOSPC);
        }
        let mut normalized: GuardedVec<'a, VirtualDirEntry<'a>> = GuardedVec::new();
        for entry in host_entries {
            if entry.name == "." || entry.name == ".." {
                continue;
            }
            if entry.name.len() >= MAX_PATH_LEN {
                return TrapReply::Errno(SentryErrno::ENAMETOOLONG);
            }
            if entry.name.is_empty() || entry.name.contains('/') || entry.name.contains('\0') {
                return TrapReply::Errno(SentryErrno::EINVAL);
            }
            normalized.push(VirtualDirEntry {
                name: GuardedString::from_str(entry.name),
                kind: entry.kind,
                inode: VirtualInode(0),
                mtime_ns: GUEST_FIXED_MTIME_NS,
            });
        }
        // Sort lexicographically by name, deduplicate, and assign deterministic synthetic
        // inodes `1..=N` completely independent of host inodes or host ordering.
        normalized.as_mut_slice().sort_unstable_by(|a, b| {
            a.name.as_str().cmp(b.name.as_str()).then_with(|| a.kind.cmp(&b.kind))
        });
        normalized.dedup_by(|a, b| a.name.as_str() == b.name.as_str());
        for (idx, entry) in normalized.iter_mut().enumerate() {
            let synthetic = u64::try_from(idx).unwrap_or(0).saturating_add(1);
            entry.inode = VirtualInode(synthetic);
        }

        let list_digest = compute_readdir_digest(normalized.as_slice());
        if let Err(e) = self.read_log.record_list(resolved.canonical.as_str(), list_digest) {
            return TrapReply::Errno(e);
        }
        TrapReply::DirEntries(normalized)
    }

    fn handle_get_env(&mut self, name: &str) -> TrapReply<'a> using alloc: Alloc<'a> {
        for (fixed_name, fixed_val) in sentry_fixed_env() {
            if name == fixed_name {
                return TrapReply::EnvValue(Some(GuardedString::from_str(fixed_val)));
            }
        }
        let found = match self.env.as_slice().binary_search_by(|(k, _)| k.as_str().cmp(name)) {
            Ok(at) => self.env.get(at).map(|(_, value)| value.as_str()),
            Err(_) => None,
        };
        if let Err(e) = self.read_log.record_env_read(name, found) {
            return TrapReply::Errno(e);
        }
        TrapReply::EnvValue(match found {
            Some(value) => Some(GuardedString::from_str(value)),
            None => None,
        })
    }

    // --- VFS Helpers -------------------------------------------------------

    fn alloc_fd(&mut self, path: GuardedString<'a>, mount: MountRoot, writable: bool) -> VirtualFd {
        let fd = VirtualFd(self.next_fd);
        self.next_fd = self.next_fd.checked_add(1).unwrap_or(FIRST_GUEST_FD);
        self.open_fds.push(OpenFdEntry { fd, path, mount, write_offset: writable.then_some(0) });
        // On wrap, skip descriptors still held by the guest. MAX_OPEN_FDS bounds the search.
        while self.open_fds.iter().any(|entry| entry.fd.0 == self.next_fd) {
            self.next_fd = self.next_fd.checked_add(1).unwrap_or(FIRST_GUEST_FD);
        }
        fd
    }

    fn nodes_for_mount(&self, mount: MountRoot) -> &[VfsNode<'a>] {
        match mount {
            MountRoot::Package | MountRoot::Workspace => self.ro_nodes.as_slice(),
            MountRoot::Out => self.out_nodes.as_slice(),
            MountRoot::Tmp => self.tmp_nodes.as_slice(),
        }
    }

    fn lookup_node_snapshot(
        &self,
        mount: MountRoot,
        canonical: &str,
    ) -> Option<(VirtualInode, VirtualNodeKind, GuardedVec<'a, u8>)> using alloc: Alloc<'a> {
        let nodes = self.nodes_for_mount(mount);
        let Ok(at) = nodes.binary_search_by(|n| n.path.as_str().cmp(canonical)) else {
            return None;
        };
        let node = nodes.get(at)?;
        Some((node.inode, node.kind, GuardedVec::from_slice(node.bytes.as_slice())))
    }

    fn upsert_writable_file(
        &mut self,
        mount: MountRoot,
        canonical: &str,
        data: &[u8],
        overwrite: bool,
    ) -> Result<(VirtualInode, u64), SentryErrno> using alloc: Alloc<'a> {
        if data.len() > CowVfs::MAX_FILE_BYTES {
            return Err(SentryErrno::ENOSPC);
        }
        let nodes = match mount {
            MountRoot::Out => &mut self.out_nodes,
            MountRoot::Tmp => &mut self.tmp_nodes,
            MountRoot::Package | MountRoot::Workspace => return Err(SentryErrno::EACCES),
        };

        // Stage missing nodes from leaf to root. Inserting in this order keeps
        // every earlier (lexicographically smaller) parent insertion index valid.
        let mut pending = [("", 0usize); MAX_PATH_COMPONENTS];
        let mut missing = 0;
        let mut cursor = canonical;
        while cursor != mount.prefix() {
            match nodes.as_slice().binary_search_by(|n| n.path.as_str().cmp(cursor)) {
                Ok(at) => {
                    let node = nodes.as_mut_slice().get_mut(at).ok_or(SentryErrno::ENOENT)?;
                    if missing == 0 {
                        if node.kind == VirtualNodeKind::Dir {
                            return Err(SentryErrno::EISDIR);
                        }
                        if overwrite {
                            node.bytes.clear();
                            node.bytes.extend_from_slice(data);
                        }
                        return Ok((node.inode, u64::try_from(node.bytes.len()).unwrap_or(u64::MAX)));
                    }
                    if node.kind != VirtualNodeKind::Dir {
                        return Err(SentryErrno::ENOTDIR);
                    }
                    break;
                }
                Err(at) => {
                    *pending.get_mut(missing).ok_or(SentryErrno::ENAMETOOLONG)? = (cursor, at);
                    missing = missing.strict_add(1);
                }
            }
            let Some((parent, _)) = cursor.rsplit_once('/') else {
                return Err(SentryErrno::EINVAL);
            };
            cursor = parent;
        }
        if missing == 0 {
            return Err(SentryErrno::EISDIR);
        }
        if missing > MAX_VFS_ENTRIES.saturating_sub(nodes.len()) {
            return Err(SentryErrno::ENOSPC);
        }

        nodes.try_reserve(missing)?;
        // Preserve the original inode order (immediate parent first, leaf last).
        let base = self.next_ephemeral_inode;
        let Ok(count) = u64::try_from(missing) else {
            return Err(SentryErrno::ENOSPC);
        };
        self.next_ephemeral_inode = base.checked_add(count).ok_or(SentryErrno::ENOSPC)?;
        let inode = VirtualInode(self.next_ephemeral_inode.strict_sub(1));
        let mut next_dir = base;
        for &(path, at) in pending.iter().take(missing) {
            let (kind, ino, bytes) = if path == canonical {
                (VirtualNodeKind::File, inode, GuardedVec::from_slice(data))
            } else {
                let dir = VirtualInode(next_dir);
                next_dir = next_dir.strict_add(1);
                (VirtualNodeKind::Dir, dir, GuardedVec::new())
            };
            nodes.insert_shift(at, VfsNode { path: GuardedString::from_str(path), kind, inode: ino, bytes })
                .map_err(|error| match error {
                    InsertError::OutOfBounds { .. } => SentryErrno::ENOSPC,
                    InsertError::Allocation(failure) => SentryErrno::from(failure),
                })?;
        }
        Ok((inode, u64::try_from(data.len()).unwrap_or(u64::MAX)))
    }
}

// ---------------------------------------------------------------------------
// Pure Helpers
// ---------------------------------------------------------------------------

fn push_parent_dirs<'a>(
    canonical: &str,
    mount_prefix: &str,
    out: &mut GuardedVec<'a, (GuardedString<'a>, VirtualNodeKind, GuardedVec<'a, u8>)>,
) -> Result<(), SentryInitError> using alloc: Alloc<'a> {
    let mut cursor = canonical;
    while let Some((parent, _)) = cursor.rsplit_once('/') {
        if parent.len() <= mount_prefix.len() {
            break;
        }
        if out.len() >= MAX_VFS_ENTRIES {
            return Err(SentryInitError::TooManyMountEntries);
        }
        out.push((
            GuardedString::from_str(parent),
            VirtualNodeKind::Dir,
            GuardedVec::new(),
        ));
        cursor = parent;
    }
    Ok(())
}

fn finalize_mount_nodes<'a>(
    mut raw: GuardedVec<'a, (GuardedString<'a>, VirtualNodeKind, GuardedVec<'a, u8>)>,
    start_inode: u64,
) -> Result<(GuardedVec<'a, VfsNode<'a>>, u64), SentryInitError> using alloc: Alloc<'a> {
    raw.as_mut_slice().sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()).then_with(|| a.1.cmp(&b.1)));
    let mut nodes: GuardedVec<'a, VfsNode<'a>> = GuardedVec::new();
    let mut next_inode = start_inode;
    for (path, kind, bytes) in raw.into_iter() {
        if let Some(prev) = nodes.as_slice().last() {
            if prev.path.as_str() == path.as_str() {
                if prev.kind == VirtualNodeKind::Dir && kind == VirtualNodeKind::Dir {
                    continue;
                }
                return Err(SentryInitError::DuplicateMountPath);
            }
        }
        let inode = VirtualInode(next_inode);
        next_inode = next_inode.saturating_add(1);
        nodes.push(VfsNode { path, kind, inode, bytes });
    }
    Ok((nodes, next_inode))
}

fn direct_child_name<'p>(dir_path: &str, candidate: &'p str) -> Option<&'p str> {
    let rest = candidate.strip_prefix(dir_path)?;
    let child = rest.strip_prefix('/')?;
    if child.is_empty() || child.contains('/') {
        return None;
    }
    Some(child)
}

fn compute_readdir_digest(entries: &[VirtualDirEntry<'_>]) -> ContentId {
    let mut hasher = Hasher::new(READDIR_LIST_DOMAIN);
    let count = u64::try_from(entries.len()).unwrap_or(u64::MAX);
    hasher.update(&count.to_le_bytes());
    for entry in entries {
        let kind_tag: u8 = match entry.kind {
            VirtualNodeKind::File => 1,
            VirtualNodeKind::Dir => 2,
        };
        hasher.update(&[kind_tag]);
        hasher.part(entry.name.as_str().as_bytes());
    }
    hasher.finish()
}
