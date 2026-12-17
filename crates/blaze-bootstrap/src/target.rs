//! Target triple descriptions, `cfg` atom tables, backend `Machine`s, and linker `Platform`s.

use blaze_export::Platform;
use blaze_export::check;
use blaze_export::pe::{PeArch, verify_pe32plus};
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
    WindowsArm64,
}

impl TargetSpec {
    /// Parses an explicit Rust target triple.
    pub fn parse<'a>(triple: &str, alloc: Alloc<'a>) -> Result<Self, BootstrapError<'a>> {
        match triple {
            "aarch64-apple-darwin" => Ok(Self::MacosArm64),
            "aarch64-unknown-linux-gnu" => Ok(Self::LinuxArm64),
            "x86_64-unknown-linux-gnu" => Ok(Self::LinuxX86_64),
            "aarch64-pc-windows-msvc" => Ok(Self::WindowsArm64),
            other => Err(BootstrapError::Target(fmt_msg(
                format_args!(
                    "unsupported target `{other}`; supported: aarch64-apple-darwin, aarch64-unknown-linux-gnu, x86_64-unknown-linux-gnu, aarch64-pc-windows-msvc"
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
        #[cfg(all(target_arch = "aarch64", target_os = "windows"))]
        {
            Some(Self::WindowsArm64)
        }
        #[cfg(not(any(
            all(target_arch = "aarch64", target_os = "macos"),
            all(target_arch = "aarch64", target_os = "linux"),
            all(target_arch = "x86_64", target_os = "linux"),
            all(target_arch = "aarch64", target_os = "windows"),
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
            Self::WindowsArm64 => "aarch64-pc-windows-msvc",
        }
    }

    /// `blaze-export` output executable format.
    pub const fn platform(self) -> Platform {
        match self {
            Self::MacosArm64 => Platform::MacosArm64,
            Self::LinuxArm64 => Platform::LinuxArm64,
            Self::LinuxX86_64 => Platform::LinuxX86_64,
            Self::WindowsArm64 => Platform::WindowsArm64,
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
            Self::WindowsArm64 => Machine {
                arch: Arch::Arm64,
                os: Os::Windows,
                // The pinned Windows baseline includes NEON but does not require LSE.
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
            Self::WindowsArm64 => WINDOWS_ARM64_CFG,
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
            Self::MacosArm64 | Self::LinuxArm64 | Self::WindowsArm64 => seal(emitted),
            Self::LinuxX86_64 => seal_x86_64(emitted),
        }
    }

    /// Checks the executable format and rejects PE images for a different architecture or a DLL.
    pub fn verify_image<'a>(self, bytes: &[u8], alloc: Alloc<'a>) -> Result<(), BootstrapError<'a>> {
        match self {
            Self::MacosArm64 => check::macho(bytes).map(|_| ()),
            Self::LinuxArm64 => check::elf(bytes).map(|_| ()),
            Self::LinuxX86_64 => check::elf_x86_64(bytes).map(|_| ()),
            Self::WindowsArm64 => {
                let facts = verify_pe32plus(bytes).map_err(|err| {
                    BootstrapError::Check(fmt_msg(format_args!("PE32+ verification failed: {err:?}"), alloc))
                })?;
                if facts.arch != PeArch::Aarch64 || facts.is_dll {
                    return Err(BootstrapError::Check(fmt_msg(
                        format_args!("expected an ARM64 PE executable, got machine {:#x}, DLL={}", facts.arch.machine(), facts.is_dll),
                        alloc,
                    )));
                }
                return Ok(());
            }
        }
        .map_err(|err| BootstrapError::Check(fmt_msg(format_args!("{err}"), alloc)))
    }
}

// Target atoms in pins/answers/rustc.json plus the bootstrap's abort-only panic strategy.
const WINDOWS_ARM64_CFG: &[(&str, Option<&str>)] = &[
    ("panic", Some("abort")),
    ("target_abi", Some("")),
    ("target_arch", Some("aarch64")),
    ("target_endian", Some("little")),
    ("target_env", Some("msvc")),
    ("target_family", Some("windows")),
    ("target_feature", Some("neon")),
    ("target_has_atomic", Some("128")),
    ("target_has_atomic", Some("16")),
    ("target_has_atomic", Some("32")),
    ("target_has_atomic", Some("64")),
    ("target_has_atomic", Some("8")),
    ("target_has_atomic", Some("ptr")),
    ("target_has_atomic_primitive_alignment", Some("128")),
    ("target_has_atomic_primitive_alignment", Some("16")),
    ("target_has_atomic_primitive_alignment", Some("32")),
    ("target_has_atomic_primitive_alignment", Some("64")),
    ("target_has_atomic_primitive_alignment", Some("8")),
    ("target_has_atomic_primitive_alignment", Some("ptr")),
    ("target_os", Some("windows")),
    ("target_pointer_width", Some("64")),
    ("target_vendor", Some("pc")),
    ("windows", None),
];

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
    for target in [TargetSpec::LinuxArm64, TargetSpec::MacosArm64, TargetSpec::WindowsArm64] {
        let desc = target.target_desc(alloc);
        assert_eq!(desc.cfg.as_slice().contains(&lse), target.machine().features & Machine::LSE != 0);
    }
}

#[cfg(test)]
#[test]
fn windows_arm64_selects_the_windows_abi_and_target_cfg() {
    let arena = blaze_own::HeapArena::new();
    let alloc = arena.alloc();
    let triple = "aarch64-pc-windows-msvc";
    let target = TargetSpec::parse(triple, alloc).unwrap();
    assert_eq!(target.triple(), triple);
    assert_eq!(target.platform(), Platform::WindowsArm64);
    assert_eq!(target.machine(), Machine { arch: Arch::Arm64, os: Os::Windows, features: 0 });
    #[cfg(all(target_arch = "aarch64", target_os = "windows"))]
    assert_eq!(TargetSpec::host_default(), target);
    assert!(matches!(TargetSpec::parse("aarch64-pc-windows-gnu", alloc), Err(BootstrapError::Target(_))));
    let desc = target.target_desc(alloc);
    assert!(desc.cfg.iter().any(|a| a.name.as_str() == "windows" && a.value.is_none()));
    assert!(!desc.cfg.iter().any(|a| a.name.as_str() == "unix"));
}
