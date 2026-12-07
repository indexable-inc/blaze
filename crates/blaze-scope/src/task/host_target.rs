//! Host target selection for [`Target::host`], isolated from `lower.rs` so the rest of
//! lowering remains checked by `host-target-fact`.

#![blaze::sans_io]
#![blaze::host_glue]

use super::lower::Target;

impl Target<'static> {
    /// The host's own target.
    pub const fn host() -> Target<'static> {
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        {
            Self::AARCH64_APPLE_DARWIN
        }
        #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
        {
            Self::AARCH64_UNKNOWN_LINUX_GNU
        }
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            Self::X86_64_UNKNOWN_LINUX_GNU
        }
        #[cfg(all(target_os = "windows", target_arch = "x86_64"))]
        {
            Self::X86_64_PC_WINDOWS_MSVC
        }
        #[cfg(all(target_os = "windows", target_arch = "aarch64"))]
        {
            Self::AARCH64_PC_WINDOWS_MSVC
        }
    }
}
