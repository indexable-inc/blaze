//! Boot snapshot. Filesystem capabilities still need to be checked per volume.

#[cfg(target_os = "linux")]
use crate::linux::{frontier, probe::{BootCalls, ProbeError, RingFacts, probe_ring}};

/// Capabilities of the running host under the startup process policy.
#[derive(Clone, Copy, Debug)]
pub struct OsKernelCaps {
    /// Includes syscall availability and policy denials.
    #[cfg(target_os = "linux")]
    pub linux: Result<BootCalls, ProbeError>,
    #[cfg(target_os = "linux")]
    pub ring: Result<RingFacts, ProbeError>,
    #[cfg(target_os = "linux")]
    pub sqe_filter: Result<(), crate::Errno>,
    /// Whether non-circular submission was accepted, retaining the kernel refusal.
    #[cfg(target_os = "linux")]
    pub sq_rewind: Result<(), crate::Errno>,
    /// GET availability only. Query the current thread separately for enablement.
    #[cfg(target_os = "linux")]
    pub rseq_slice_extension: Result<(), crate::Errno>,
    #[cfg(target_os = "macos")]
    pub darwin: crate::posix::proc::DarwinCaps,
    /// Both CreateIoRing and CloseIoRing are exported.
    #[cfg(windows)]
    pub io_ring: bool,
}

impl OsKernelCaps {
    /// Run once in the top-level process before worker threads and sandboxing.
    pub fn probe() -> Self {
        Self {
            #[cfg(target_os = "linux")]
            linux: BootCalls::probe(),
            #[cfg(target_os = "linux")]
            ring: probe_ring(),
            #[cfg(target_os = "linux")]
            sqe_filter: frontier::probe_sqe_filter(),
            #[cfg(target_os = "linux")]
            sq_rewind: frontier::probe_sq_rewind(),
            #[cfg(target_os = "linux")]
            rseq_slice_extension: match frontier::rseq_slice_extension() {
                Ok(_) | Err(crate::Errno::Nxio) => Ok(()),
                Err(error) => Err(error),
            },
            #[cfg(target_os = "macos")]
            darwin: crate::posix::proc::DarwinCaps::probe(),
            #[cfg(windows)]
            io_ring: crate::windows::io::IoRingApi::probe().is_some(),
        }
    }
}
