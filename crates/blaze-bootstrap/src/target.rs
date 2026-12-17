//! Target triple descriptions, `cfg` atom tables, backend `Machine`s, and linker `Platform`s.

use blaze_export::Platform;
use blaze_export::check::{self, CheckError};
use blaze_own::Alloc;
use blaze_tier::record::{Emitted, FormError, Sealed, seal, seal_x86_64};
use blaze_tier::{Arch, Machine, Os};
use blaze_unit_graph::{CfgAtom, TargetDesc};

use crate::error::{BootstrapError, fmt_msg};

/// Supported offline native bootstrap targets.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TargetSpec {
    MacosArm64,
    LinuxArm64,
    LinuxX86_64,
}

impl TargetSpec {
    /// Parses an explicit Rust target triple.
    pub fn parse<'a>(triple: &str, alloc: Alloc<'a>) -> Result<Self, BootstrapError<'a>> {
        match triple {
            "aarch64-apple-darwin" => Ok(Self::MacosArm64),
            "aarch64-unknown-linux-gnu" => Ok(Self::LinuxArm64),
            "x86_64-unknown-linux-gnu" => Ok(Self::LinuxX86_64),
            other => Err(BootstrapError::Target(fmt_msg(
                format_args!(
                    "unsupported target `{other}`; supported: aarch64-apple-darwin, aarch64-unknown-linux-gnu, x86_64-unknown-linux-gnu"
                ),
                alloc,
            ))),
        }
    }

    /// Only a matching native platform can execute a JIT image.
    pub const fn host() -> Option<Self> {
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            Some(Self::MacosArm64)
        }
        #[cfg(all(target_arch = "aarch64", target_os = "linux"))]
        {
            Some(Self::LinuxArm64)
        }
        #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
        {
            Some(Self::LinuxX86_64)
        }
        #[cfg(not(any(
            all(target_arch = "aarch64", target_os = "macos"),
            all(target_arch = "aarch64", target_os = "linux"),
            all(target_arch = "x86_64", target_os = "linux"),
        )))]
        {
            None
        }
    }

    /// Keep the offline build default available to cross-compiling hosts.
    pub const fn host_default() -> Self {
        match Self::host() {
            Some(host) => host,
            None => Self::LinuxX86_64,
        }
    }

    /// Canonical Rust target triple string.
    pub const fn triple(self) -> &'static str {
        match self {
            Self::MacosArm64 => "aarch64-apple-darwin",
            Self::LinuxArm64 => "aarch64-unknown-linux-gnu",
            Self::LinuxX86_64 => "x86_64-unknown-linux-gnu",
        }
    }

    /// `blaze-export` output executable format.
    pub const fn platform(self) -> Platform {
        match self {
            Self::MacosArm64 => Platform::MacosArm64,
            Self::LinuxArm64 => Platform::LinuxArm64,
            Self::LinuxX86_64 => Platform::LinuxX86_64,
        }
    }

    /// `blaze-tier` / `blaze-emit` target machine descriptor.
    pub const fn machine(self) -> Machine {
        match self {
            Self::MacosArm64 => Machine {
                arch: Arch::Arm64,
                os: Os::MacOs,
                features: Machine::LSE | Machine::DOTPROD,
            },
            Self::LinuxArm64 => Machine {
                arch: Arch::Arm64,
                os: Os::Linux,
                // Generic Linux includes ARMv8.0 CPUs without LSE.
                features: 0,
            },
            Self::LinuxX86_64 => Machine {
                arch: Arch::X86_64,
                os: Os::Linux,
                features: 0,
            },
        }
    }

    /// Builds a `blaze-unit-graph` [`TargetDesc`] with the target's full `cfg` atom set.
    pub fn target_desc<'a>(self, alloc: Alloc<'a>) -> TargetDesc<'a> {
        let atoms = match self {
            Self::MacosArm64 => MACOS_ARM64_CFG,
            Self::LinuxArm64 => LINUX_ARM64_CFG,
            Self::LinuxX86_64 => LINUX_X86_64_CFG,
        };
        let cfg = atoms.iter().map(|&(name, value)| match value {
            Some(v) => CfgAtom::pair(name, v, alloc),
            None => CfgAtom::flag(name, alloc),
        });
        TargetDesc::new(self.triple(), cfg, alloc)
    }

    /// Seals an emitted `bzcode10` record for this target's ISA.
    pub fn seal<'a>(self, emitted: Emitted<'a>) -> Result<Sealed<'a>, FormError> {
        match self {
            Self::MacosArm64 | Self::LinuxArm64 => seal(emitted),
            Self::LinuxX86_64 => seal_x86_64(emitted),
        }
    }

    /// Structurally verifies the linked native binary image with `blaze-export::check`.
    pub fn verify_image(self, bytes: &[u8]) -> Result<(), CheckError> {
        match self {
            Self::MacosArm64 => {
                let _facts = check::macho(bytes)?;
                Ok(())
            }
            Self::LinuxArm64 => {
                let _facts = check::elf(bytes)?;
                Ok(())
            }
            Self::LinuxX86_64 => {
                let _facts = check::elf_x86_64(bytes)?;
                Ok(())
            }
        }
    }
}

const MACOS_ARM64_CFG: &[(&str, Option<&str>)] = &[
    ("panic", Some("abort")),
    ("target_abi", Some("")),
    ("target_arch", Some("aarch64")),
    ("target_endian", Some("little")),
    ("target_env", Some("")),
    ("target_family", Some("unix")),
    ("target_feature", Some("aes")),
    ("target_feature", Some("crc")),
    ("target_feature", Some("dit")),
    ("target_feature", Some("dotprod")),
    ("target_feature", Some("dpb")),
    ("target_feature", Some("dpb2")),
    ("target_feature", Some("fcma")),
    ("target_feature", Some("fhm")),
    ("target_feature", Some("flagm")),
    ("target_feature", Some("fp16")),
    ("target_feature", Some("frintts")),
    ("target_feature", Some("jsconv")),
    ("target_feature", Some("lor")),
    ("target_feature", Some("lse")),
    ("target_feature", Some("neon")),
    ("target_feature", Some("paca")),
    ("target_feature", Some("pacg")),
    ("target_feature", Some("pan")),
    ("target_feature", Some("pmuv3")),
    ("target_feature", Some("ras")),
    ("target_feature", Some("rcpc")),
    ("target_feature", Some("rcpc2")),
    ("target_feature", Some("rdm")),
    ("target_feature", Some("sb")),
    ("target_feature", Some("sha2")),
    ("target_feature", Some("sha3")),
    ("target_feature", Some("ssbs")),
    ("target_feature", Some("vh")),
    ("target_has_atomic", Some("128")),
    ("target_has_atomic", Some("16")),
    ("target_has_atomic", Some("32")),
    ("target_has_atomic", Some("64")),
    ("target_has_atomic", Some("8")),
    ("target_has_atomic", Some("ptr")),
    ("target_os", Some("macos")),
    ("target_pointer_width", Some("64")),
    ("target_vendor", Some("apple")),
    ("unix", None),
];

const LINUX_ARM64_CFG: &[(&str, Option<&str>)] = &[
    ("panic", Some("abort")),
    ("target_abi", Some("")),
    ("target_arch", Some("aarch64")),
    ("target_endian", Some("little")),
    ("target_env", Some("gnu")),
    ("target_family", Some("unix")),
    ("target_feature", Some("neon")),
    ("target_has_atomic", Some("128")),
    ("target_has_atomic", Some("16")),
    ("target_has_atomic", Some("32")),
    ("target_has_atomic", Some("64")),
    ("target_has_atomic", Some("8")),
    ("target_has_atomic", Some("ptr")),
    ("target_os", Some("linux")),
    ("target_pointer_width", Some("64")),
    ("target_vendor", Some("unknown")),
    ("unix", None),
];

const LINUX_X86_64_CFG: &[(&str, Option<&str>)] = &[
    ("panic", Some("abort")),
    ("target_abi", Some("")),
    ("target_arch", Some("x86_64")),
    ("target_endian", Some("little")),
    ("target_env", Some("gnu")),
    ("target_family", Some("unix")),
    ("target_feature", Some("fxsr")),
    ("target_feature", Some("sse")),
    ("target_feature", Some("sse2")),
    ("target_has_atomic", Some("16")),
    ("target_has_atomic", Some("32")),
    ("target_has_atomic", Some("64")),
    ("target_has_atomic", Some("8")),
    ("target_has_atomic", Some("ptr")),
    ("target_os", Some("linux")),
    ("target_pointer_width", Some("64")),
    ("target_vendor", Some("unknown")),
    ("unix", None),
];

#[cfg(test)]
#[test]
fn arm64_lse_matches_target_cfg() {
    let arena = blaze_own::HeapArena::new();
    let alloc = arena.alloc();
    let lse = CfgAtom::pair("target_feature", "lse", alloc);
    assert_eq!(TargetSpec::LinuxArm64.machine().features & Machine::LSE, 0);
    assert_ne!(TargetSpec::MacosArm64.machine().features & Machine::LSE, 0);
    for target in [TargetSpec::LinuxArm64, TargetSpec::MacosArm64] {
        let desc = target.target_desc(alloc);
        assert_eq!(desc.cfg.as_slice().contains(&lse), target.machine().features & Machine::LSE != 0);
    }
}
