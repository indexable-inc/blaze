//! A raw disk's facts on macOS (D182): the `DKIOC*` ioctls of sys/disk.h on a descriptor of
//! `/dev/rdiskN` the grant names. The facts query only: no raw writes on macOS yet.
//!
//! | fact | call | absent |
//! |---|---|---|
//! | logical block | `DKIOCGETBLOCKSIZE` | (always there) |
//! | physical block | `DKIOCGETPHYSICALBLOCKSIZE` | the logical block |
//! | size | `DKIOCGETBLOCKCOUNT` times the logical block | (always there) |
//! | forced unit access, unmap | `DKIOCGETFEATURES` | neither |
//!
//! macOS reports no atomic write unit and no queue depth for a disk: blaze takes one logical
//! block and a queue of 1. It reports no volatile cache either; blaze takes one (every Apple
//! SSD has a cache `F_FULLFSYNC` flushes).

use core::ffi::c_ulong;

use crate::{Errno, Fd};

/// `DKIOCGETBLOCKSIZE`: `_IOR('d', 24, uint32_t)`.
const DKIOCGETBLOCKSIZE: c_ulong = 0x4004_6418;
/// `DKIOCGETBLOCKCOUNT`: `_IOR('d', 25, uint64_t)`.
const DKIOCGETBLOCKCOUNT: c_ulong = 0x4008_6419;
/// `DKIOCGETFEATURES`: `_IOR('d', 76, uint32_t)`.
const DKIOCGETFEATURES: c_ulong = 0x4004_644c;
/// `DKIOCGETPHYSICALBLOCKSIZE`: `_IOR('d', 77, uint32_t)`.
const DKIOCGETPHYSICALBLOCKSIZE: c_ulong = 0x4004_644d;

/// `DK_FEATURE_UNMAP` (sys/disk.h).
pub const DK_FEATURE_UNMAP: u32 = 0x0000_0010;
/// `DK_FEATURE_FORCE_UNIT_ACCESS` (sys/disk.h).
pub const DK_FEATURE_FORCE_UNIT_ACCESS: u32 = 0x0000_0001;

/// What a raw disk says of itself.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DiskFacts {
    pub logical: u32,
    pub physical: u32,
    pub blocks: u64,
    /// `DKIOCGETFEATURES`' bits.
    pub features: u32,
}

/// One `DKIOC*` read of a `T` (an integer: any bytes valid).
///
/// # Safety
///
/// `request` is a synchronous disk `_IOR` writing exactly one `T`. Every bit pattern
/// must be valid for `T`, including a partial write on failure.
unsafe fn ask<T: Copy>(fd: Fd, request: c_ulong, zero: T) -> Result<T, Errno> {
    let mut value = zero;
    // SAFETY: the caller pairs this synchronous _IOR with its all-bits-valid
    // output type. The exclusive local is aligned and lives through the call.
    unsafe { crate::posix::io::ioctl(fd, request, core::ptr::addr_of_mut!(value).cast()) }?;
    Ok(value)
}

/// `fcntl(F_PREALLOCATE)`: `len` bytes allocated past the file's physical end, all or none
/// (`F_ALLOCATEALL`), not contiguous. The length is unchanged: `ftruncate` after sets it,
/// and APFS then reads the allocated range as zeros without writing them. Used by bstd's
/// block `OverFile` at its making.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn preallocate(fd: Fd, len: u64) -> Result<(), Errno> {
    let Ok(length) = i64::try_from(len) else {
        return Err(Errno::Inval);
    };
    let mut store = crate::posix::io::Fstore {
        flags: crate::posix::io::AllocateFlags::ALL,
        posmode: crate::posix::io::PosMode::PHYSICAL_END,
        offset: 0,
        length,
        bytes_alloc: 0,
    };
    crate::posix::io::preallocate(fd, &mut store)
}

/// `fcntl(F_PUNCHHOLE)`: `len` bytes at `at` deallocated, reading as zeros; both multiples of
/// the file system's block (APFS refuses others `EINVAL`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn punch_hole(fd: Fd, at: u64, len: u64) -> Result<(), Errno> {
    crate::posix::io::punch_hole(fd, at, len)
}

/// The facts of the raw disk `fd`. A descriptor that is not a disk fails `ENOTTY`.
#[blaze::nopanic]
pub fn disk_facts(fd: Fd) -> Result<DiskFacts, Errno> {
    // SAFETY: sys/disk.h encodes GETBLOCKCOUNT as a u64 and the other three as
    // u32. These synchronous disk queries retain no pointer and all bit patterns fit.
    unsafe {
        let logical: u32 = ask(fd, DKIOCGETBLOCKSIZE, 0u32)?;
        let blocks: u64 = ask(fd, DKIOCGETBLOCKCOUNT, 0u64)?;
        let physical: u32 = match ask(fd, DKIOCGETPHYSICALBLOCKSIZE, 0u32) {
            Ok(physical) if physical != 0 => physical,
            Ok(_) | Err(Errno::NoTty) => logical,
            Err(error) => return Err(error),
        };
        let features: u32 = match ask(fd, DKIOCGETFEATURES, 0u32) {
            Ok(features) => features,
            Err(Errno::NoTty) => 0,
            Err(error) => return Err(error),
        };
        Ok(DiskFacts { logical, physical, blocks, features })
    }
}
