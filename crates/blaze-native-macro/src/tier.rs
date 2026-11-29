//! 2-Tier execution classifier ([`ExecTier`]) and deterministic content-addressed native module
//! key ([`NativeModuleKey`]).
//!
//! Blaze compiles pure-Rust proc macros and pure-Rust `build.rs` scripts through its own
//! `blaze-lir -> blaze-emit` native ARM64 JIT/SOTA pipeline and executes them via direct
//! in-process native function calls (`ExecTier::InProcessNative`) with zero Wasm, zero Wasmtime,
//! zero Cranelift, zero LFI, and zero child-process IPC overhead.
//!
//! Only `build.rs` scripts that spawn host commands (`cc`/`clang`/`cmake`) or link native C
//! libraries route to the hardware-isolated hypervisor micro-VM (`ExecTier::MicroVm`).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;
use core::mem::DropGuard;

use blaze_blake3::Hasher;
use blaze_id::{ContentId, CrateItemKey};
use blaze_own::{AllocFailure, BrandedAlloc, UnmanagedVec};

/// Domain separator for [`NativeModuleKey`] BLAKE3 derivation.
pub const NATIVE_MODULE_KEY_DOMAIN: &str = "blaze v2 native macro module 1";

/// Execution tier for a proc-macro crate or `build.rs` build script.
///
/// Strictly 2 tiers:
/// - [`ExecTier::InProcessNative`]: direct in-process native ARM64 JIT/SOTA function call via
///   `blaze-lir -> blaze-emit` with explicit host-ABI read-tracing callbacks.
/// - [`ExecTier::MicroVm`]: hardware-isolated hypervisor micro-VM for `build.rs` scripts that
///   spawn host compilers/tools (`cc`, `clang`, `cmake`) or link native C libraries.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum ExecTier {
    /// Direct in-process native function call (all proc macros and pure-Rust `build.rs`).
    InProcessNative = 1,
    /// Hardware-isolated hypervisor micro-VM (native-toolchain / C-linking `build.rs` only).
    MicroVm = 2,
}

impl ExecTier {
    /// Canonical single-byte representation.
    #[inline]
    pub const fn to_u8(self) -> u8 {
        match self {
            ExecTier::InProcessNative => 1,
            ExecTier::MicroVm => 2,
        }
    }

    /// Decodes a canonical single-byte representation.
    #[inline]
    pub const fn from_u8(tag: u8) -> Option<ExecTier> {
        match tag {
            1 => Some(ExecTier::InProcessNative),
            2 => Some(ExecTier::MicroVm),
            _ => None,
        }
    }

    /// Returns `true` if execution runs directly in-process via native ARM64 JIT/SOTA code.
    #[inline]
    pub const fn is_in_process(self) -> bool {
        match self {
            ExecTier::InProcessNative => true,
            ExecTier::MicroVm => false,
        }
    }

    /// Returns `true` if execution requires the hypervisor micro-VM.
    #[inline]
    pub const fn requires_micro_vm(self) -> bool {
        match self {
            ExecTier::InProcessNative => false,
            ExecTier::MicroVm => true,
        }
    }
}

/// Native target instruction set architecture for compiled in-process macro modules.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum TargetIsa {
    /// 64-bit ARM (Apple Silicon macOS and arm64 Linux).
    Arm64 = 1,
    /// 64-bit x86 (Linux / macOS secondary target).
    X86_64 = 2,
}

impl TargetIsa {
    /// Canonical single-byte wire tag.
    #[inline]
    pub const fn to_u8(self) -> u8 {
        match self {
            TargetIsa::Arm64 => 1,
            TargetIsa::X86_64 => 2,
        }
    }

    /// Decodes a canonical single-byte wire tag.
    #[inline]
    pub const fn from_u8(tag: u8) -> Option<TargetIsa> {
        match tag {
            1 => Some(TargetIsa::Arm64),
            2 => Some(TargetIsa::X86_64),
            _ => None,
        }
    }
}

/// Target operating system ABI for compiled in-process macro modules.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum TargetOs {
    /// macOS (Darwin ARM64 / x86_64).
    MacOs = 1,
    /// Linux (ARM64 / x86_64).
    Linux = 2,
}

impl TargetOs {
    /// Canonical single-byte wire tag.
    #[inline]
    pub const fn to_u8(self) -> u8 {
        match self {
            TargetOs::MacOs => 1,
            TargetOs::Linux => 2,
        }
    }

    /// Decodes a canonical single-byte wire tag.
    #[inline]
    pub const fn from_u8(tag: u8) -> Option<TargetOs> {
        match tag {
            1 => Some(TargetOs::MacOs),
            2 => Some(TargetOs::Linux),
            _ => None,
        }
    }
}

/// Portable target ISA + OS descriptor (zero host strings or paths).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TargetTriple {
    pub isa: TargetIsa,
    pub os: TargetOs,
}

impl TargetTriple {
    /// Apple Silicon macOS (`arm64-macos`).
    pub const ARM64_MACOS: TargetTriple = TargetTriple { isa: TargetIsa::Arm64, os: TargetOs::MacOs };

    /// ARM64 Linux (`arm64-linux`).
    pub const ARM64_LINUX: TargetTriple = TargetTriple { isa: TargetIsa::Arm64, os: TargetOs::Linux };

    /// x86_64 Linux (`x86_64-linux`).
    pub const X86_64_LINUX: TargetTriple = TargetTriple { isa: TargetIsa::X86_64, os: TargetOs::Linux };

    /// Creates a [`TargetTriple`] from an ISA and OS pair.
    #[inline]
    pub const fn new(isa: TargetIsa, os: TargetOs) -> TargetTriple {
        TargetTriple { isa, os }
    }
}

/// Static capability facts observed on a `build.rs` script crate.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ScriptFeatures {
    /// Script invokes external host commands (e.g. `Command::new`, `cmake`, `clang`, `make`).
    pub has_command_spawn: bool,
    /// Package manifest declares native `links = "..."` or links native C archives.
    pub has_c_links: bool,
    /// Build-dependencies pull in a C/C++ build driver (`cc`, `cmake`, `bindgen`, `pkg-config`).
    pub has_cc_dep: bool,
    /// Crate builds cleanly on pure Rust / `bstd` without native C toolchains.
    pub pure_rust_bstd: bool,
}

impl ScriptFeatures {
    /// Pure-Rust `build.rs` with zero external process spawns and zero native C linking.
    pub const PURE_RUST_BSTD: ScriptFeatures = ScriptFeatures {
        has_command_spawn: false,
        has_c_links: false,
        has_cc_dep: false,
        pure_rust_bstd: true,
    };

    /// Returns `true` if the build script requires host toolchain spawning or native C linking.
    #[inline]
    pub const fn needs_native_toolchain(&self) -> bool {
        self.has_command_spawn || self.has_c_links || self.has_cc_dep
    }
}

/// Complete static classification facts for a proc-macro crate or `build.rs` script.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct MacroCrateFacts {
    /// Crate invokes external host processes (`cc`/`clang`/`cmake`/shell tools).
    pub has_command_spawn: bool,
    /// Package declares native C `links` or links C libraries.
    pub has_c_links: bool,
    /// Build-dependencies include a native C compiler driver (`cc`, `cmake`, etc.).
    pub has_cc_dep: bool,
    /// Crate is a Rust `proc-macro` crate (`derive`, attribute, or function-like macro).
    pub is_proc_macro: bool,
    /// Crate compiles cleanly as pure Rust / `bstd`.
    pub pure_rust_bstd: bool,
}

impl MacroCrateFacts {
    /// Constructs facts for a proc-macro crate.
    #[inline]
    pub const fn proc_macro(pure_rust_bstd: bool) -> MacroCrateFacts {
        MacroCrateFacts {
            has_command_spawn: false,
            has_c_links: false,
            has_cc_dep: false,
            is_proc_macro: true,
            pure_rust_bstd,
        }
    }

    /// Constructs facts for a `build.rs` script from its [`ScriptFeatures`].
    #[inline]
    pub const fn build_script(features: ScriptFeatures) -> MacroCrateFacts {
        MacroCrateFacts {
            has_command_spawn: features.has_command_spawn,
            has_c_links: features.has_c_links,
            has_cc_dep: features.has_cc_dep,
            is_proc_macro: false,
            pure_rust_bstd: features.pure_rust_bstd,
        }
    }

    /// Projects the build-script capability subset out of these crate facts.
    #[inline]
    pub const fn script_features(&self) -> ScriptFeatures {
        ScriptFeatures {
            has_command_spawn: self.has_command_spawn,
            has_c_links: self.has_c_links,
            has_cc_dep: self.has_cc_dep,
            pure_rust_bstd: self.pure_rust_bstd,
        }
    }
}

/// Classifies a proc-macro crate or `build.rs` script into one of the two native execution tiers.
///
/// - Every proc macro runs as [`ExecTier::InProcessNative`] (direct native ARM64 JIT/SOTA call).
/// - Every pure-Rust `build.rs` (no command spawn, no C linking, no `cc` build-dep) runs as
///   [`ExecTier::InProcessNative`].
/// - Only `build.rs` scripts that spawn host commands or link native C route to
///   [`ExecTier::MicroVm`].
#[inline]
pub const fn classify_execution_tier(facts: MacroCrateFacts) -> ExecTier {
    if facts.is_proc_macro {
        return ExecTier::InProcessNative;
    }
    if facts.has_command_spawn || facts.has_c_links || facts.has_cc_dep {
        ExecTier::MicroVm
    } else {
        ExecTier::InProcessNative
    }
}

/// Deterministic content-addressed BLAKE3 key identifying a compiled native macro or pure-Rust
/// build-script module (`BZNM01`).
///
/// Covers strictly portable, item-relative inputs (crate identity digest, target ISA/OS, host ABI
/// version, and dependency content digests) with zero host paths, timestamps, or process IDs
/// (Rule #21).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(transparent)]
pub struct NativeModuleKey(pub ContentId);

impl NativeModuleKey {
    /// Constructs a [`NativeModuleKey`] directly from raw digest bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> NativeModuleKey {
        NativeModuleKey(ContentId(bytes))
    }

    /// Returns the raw 32-byte digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0.0
    }

    /// Returns the underlying portable [`ContentId`].
    #[inline]
    pub const fn content_id(&self) -> ContentId {
        self.0
    }

    /// Computes the deterministic [`NativeModuleKey`] over pre-sorted, deduplicated
    /// `dependency_digests` with zero heap allocation.
    ///
    /// If `dependency_digests` may be unsorted or contain duplicates, use
    /// [`NativeModuleKey::compute_canonical`].
    pub fn compute(
        crate_identity: CrateItemKey,
        target: TargetTriple,
        abi_version: u32,
        dependency_digests: &[ContentId],
    ) -> NativeModuleKey {
        let mut hasher = Hasher::new_derive_key(NATIVE_MODULE_KEY_DOMAIN);
        hasher.update(&crate_identity.0.0);
        hasher.update(&[target.isa.to_u8(), target.os.to_u8()]);
        hasher.update(&abi_version.to_le_bytes());
        let dep_count = u64::try_from(dependency_digests.len()).unwrap_or(u64::MAX);
        hasher.update(&dep_count.to_le_bytes());
        for dep in dependency_digests {
            hasher.update(&dep.0);
        }
        NativeModuleKey(ContentId(hasher.finalize()))
    }

    /// Computes the order- and duplicate-independent canonical [`NativeModuleKey`] by sorting and
    /// deduplicating `dependency_digests` in a temporary branded scratch buffer that is freed
    /// before returning (zero leaked allocations).
    pub fn compute_canonical<'id, A: Allocator>(
        crate_identity: CrateItemKey,
        target: TargetTriple,
        abi_version: u32,
        dependency_digests: &[ContentId],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<NativeModuleKey, AllocFailure> {
        let scratch = crate::unmanaged::try_clone_slice(dependency_digests, alloc)?;
        let mut scratch_guard = DropGuard::new(scratch, |vec: UnmanagedVec<'id, ContentId>| {
            vec.free(alloc);
        });
        scratch_guard.as_mut_slice().sort_unstable();

        // Deduplicate sorted digests in place without allocating.
        let len = scratch_guard.len();
        let mut write = 0usize;
        let mut read = 0usize;
        while read < len {
            let Some(&cur) = scratch_guard.as_slice().get(read) else {
                break;
            };
            let is_dup = if write > 0 {
                scratch_guard.as_slice().get(write - 1) == Some(&cur)
            } else {
                false
            };
            if !is_dup {
                if write != read
                    && let Some(dst) = scratch_guard.as_mut_slice().get_mut(write)
                {
                    *dst = cur;
                }
                write += 1;
            }
            read += 1;
        }
        scratch_guard.truncate(write);

        let key = NativeModuleKey::compute(
            crate_identity,
            target,
            abi_version,
            scratch_guard.as_slice(),
        );
        Ok(key)
    }
}

impl fmt::Display for NativeModuleKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

impl fmt::LowerHex for NativeModuleKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::LowerHex::fmt(&self.0, f)
    }
}
