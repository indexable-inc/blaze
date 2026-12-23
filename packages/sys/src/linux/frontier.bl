//! Optional Linux UAPI beyond the baseline ring. Probe independently of uname.
use super::{SetupFlags, UringParams, close, io_uring_setup, nr, raw};
use crate::Errno;

pub const IORING_SETUP_SQPOLL: u32 = SetupFlags::SQ_POLL.bits();
pub const IORING_SETUP_NO_SQARRAY: u32 = 1 << 16;
/// Submit from index zero each time. Requires NO_SQARRAY and excludes SQPOLL.
pub const IORING_SETUP_SQ_REWIND: u32 = 1 << 20;
pub const IORING_REGISTER_RESTRICTIONS: u32 = 11;
/// Classic BPF SQE filters have their own register opcode.
pub const IORING_REGISTER_BPF_FILTER: u32 = 37;
pub const IORING_OP_STATX: u8 = 21;
pub const IORING_OP_OPENAT2: u8 = 28;

pub const PR_RSEQ_SLICE_EXTENSION: usize = 79;
pub const PR_RSEQ_SLICE_EXTENSION_GET: usize = 1;
pub const PR_RSEQ_SLICE_EXT_ENABLE: usize = 1;

/// Query the calling thread without registering rseq or changing scheduling.
/// A successful false means the query exists but the thread has no extension enabled.
/// ENXIO also indicates support, with no registered rseq area.
pub fn rseq_slice_extension() -> Result<bool, Errno> {
    // SAFETY: GET takes only scalar arguments and all reserved words are zero.
    let flags = raw::check(unsafe {
        raw::syscall5(nr::PRCTL, PR_RSEQ_SLICE_EXTENSION, PR_RSEQ_SLICE_EXTENSION_GET, 0, 0, 0)
    })?;
    Ok(flags & PR_RSEQ_SLICE_EXT_ENABLE != 0)
}

/// Verify the required flag pair on a temporary ring without starting a poller.
pub fn probe_sq_rewind() -> Result<(), Errno> {
    let mut params = UringParams {
        flags: IORING_SETUP_NO_SQARRAY | IORING_SETUP_SQ_REWIND,
        ..UringParams::default()
    };
    close(io_uring_setup(1, &mut params)?)
}

/// A recognized filter registration reads one user record. A null record
/// yields EFAULT without installing any filter. Preserve all other refusals.
pub fn probe_sqe_filter() -> Result<(), Errno> {
    let mut params = UringParams {
        flags: SetupFlags::R_DISABLED.bits(),
        ..UringParams::default()
    };
    let ring = io_uring_setup(1, &mut params)?;
    // SAFETY: the descriptor is live, and the kernel checks the null user pointer.
    let result = raw::check(unsafe {
        raw::syscall4(
            nr::IO_URING_REGISTER,
            super::fs::arg(ring.fd()),
            IORING_REGISTER_BPF_FILTER,
            0,
            1,
        )
    });
    close(ring)?;
    match result {
        Err(Errno::Fault) | Ok(_) => Ok(()),
        Err(error) => Err(error),
    }
}

impl super::probe::RingFacts {
    /// The register-probe bitmap advertises STATX.
    pub fn statx(&self) -> bool {
        self.op(IORING_OP_STATX)
    }

    /// The register-probe bitmap advertises OPENAT2.
    pub fn openat2(&self) -> bool {
        self.op(IORING_OP_OPENAT2)
    }
}
