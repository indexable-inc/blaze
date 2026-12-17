//! The `libc` crate as the oracle for this module: every `#[repr(C)]` type's size, alignment
//! and read offsets, every constant's value and every error number, the declarations' types
//! by fn-pointer coercion, and the status macros on every low word. Deleted with the `libc`
//! dev-dependency (D180).

use core::ffi::{c_char, c_int};
use core::mem::offset_of;

use super::*;
use crate::Errno;

use crate::posix::same_shape;

/// Each named field at libc's offset.
macro_rules! same_offsets {
    ($ours:ty, $theirs:ty, $($field:ident),*) => {
        $(assert_eq!(
            offset_of!($ours, $field),
            offset_of!($theirs, $field),
            concat!(stringify!($ours), ".", stringify!($field)),
        );)*
    };
}

use crate::posix::abi_number;

#[test]
fn the_layouts_are_libcs() {
    same_shape::<stat, libc::stat>();
    same_offsets!(stat, libc::stat, st_dev, st_ino, st_nlink, st_mode, st_uid, st_gid, st_rdev, st_size, st_blksize, st_blocks, st_atime, st_atime_nsec, st_mtime, st_mtime_nsec, st_ctime, st_ctime_nsec);
    #[cfg(target_os = "linux")]
    {
        same_shape::<statfs, libc::statfs>();
        same_shape::<Elf64_Phdr, libc::Elf64_Phdr>();
        same_offsets!(Elf64_Phdr, libc::Elf64_Phdr, p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align);
        same_shape::<Sysinfo, libc::sysinfo>();
        same_offsets!(Sysinfo, libc::sysinfo, uptime, loads, totalram, freeram, sharedram, bufferram, totalswap, freeswap, procs, totalhigh, freehigh, mem_unit);
        same_shape::<RemoteSlice, libc::iovec>();
        assert_eq!(offset_of!(RemoteSlice, base), offset_of!(libc::iovec, iov_base));
        assert_eq!(offset_of!(RemoteSlice, len), offset_of!(libc::iovec, iov_len));
    }
    #[cfg(target_os = "macos")]
    {
        same_offsets!(stat, libc::stat, st_birthtime, st_flags, st_gen);
        same_shape::<statfs, libc::statfs>();
        same_offsets!(statfs, libc::statfs, f_bsize, f_iosize, f_blocks, f_bfree, f_bavail, f_files, f_ffree, f_fsid, f_owner, f_type, f_flags, f_fssubtype, f_fstypename, f_mntonname, f_mntfromname, f_flags_ext);
        same_shape::<attrlist, libc::attrlist>();
        same_offsets!(attrlist, libc::attrlist, bitmapcount, reserved, commonattr, volattr, dirattr, fileattr, forkattr);
        same_shape::<fstore_t, libc::fstore_t>();
        assert_eq!(offset_of!(fstore_t, flags), offset_of!(libc::fstore_t, fst_flags));
        assert_eq!(offset_of!(fstore_t, posmode), offset_of!(libc::fstore_t, fst_posmode));
        assert_eq!(offset_of!(fstore_t, offset), offset_of!(libc::fstore_t, fst_offset));
        assert_eq!(offset_of!(fstore_t, length), offset_of!(libc::fstore_t, fst_length));
        assert_eq!(offset_of!(fstore_t, bytes_alloc), offset_of!(libc::fstore_t, fst_bytesalloc));
        same_shape::<radvisory, libc::radvisory>();
        assert_eq!(offset_of!(radvisory, offset), offset_of!(libc::radvisory, ra_offset));
        assert_eq!(offset_of!(radvisory, count), offset_of!(libc::radvisory, ra_count));
        assert_eq!(size_of::<posix_spawnattr_t>(), size_of::<libc::posix_spawnattr_t>());
        assert_eq!(size_of::<posix_spawn_file_actions_t>(), size_of::<libc::posix_spawn_file_actions_t>());
    }
}

#[test]
fn the_constants_are_libcs() {
    {
        assert_eq!(abi_number(WNOHANG), abi_number(libc::WNOHANG), "WNOHANG");
        assert_eq!(abi_number(WEXITED), abi_number(libc::WEXITED), "WEXITED");
        assert_eq!(abi_number(WNOWAIT), abi_number(libc::WNOWAIT), "WNOWAIT");
        assert_eq!(abi_number(P_PID), abi_number(libc::P_PID), "P_PID");
        assert_eq!(abi_number(S_IFMT), abi_number(libc::S_IFMT), "S_IFMT");
        assert_eq!(abi_number(S_IFDIR), abi_number(libc::S_IFDIR), "S_IFDIR");
        assert_eq!(abi_number(S_IFREG), abi_number(libc::S_IFREG), "S_IFREG");
        assert_eq!(abi_number(S_IFLNK), abi_number(libc::S_IFLNK), "S_IFLNK");
        assert_eq!(abi_number(S_IFIFO), abi_number(libc::S_IFIFO), "S_IFIFO");
        assert_eq!(abi_number(S_IFSOCK), abi_number(libc::S_IFSOCK), "S_IFSOCK");
        assert_eq!(abi_number(S_IFBLK), abi_number(libc::S_IFBLK), "S_IFBLK");
        assert_eq!(abi_number(S_IFCHR), abi_number(libc::S_IFCHR), "S_IFCHR");
        assert_eq!(abi_number(DT_DIR), abi_number(libc::DT_DIR), "DT_DIR");
        assert_eq!(abi_number(DT_UNKNOWN), abi_number(libc::DT_UNKNOWN), "DT_UNKNOWN");
        assert_eq!(abi_number(STDOUT_FILENO), abi_number(libc::STDOUT_FILENO), "STDOUT_FILENO");
        assert_eq!(abi_number(PATH_MAX), abi_number(libc::PATH_MAX), "PATH_MAX");
        assert_eq!(abi_number(PRIO_PROCESS), abi_number(libc::PRIO_PROCESS), "PRIO_PROCESS");
    }
    #[cfg(target_os = "linux")]
    {
        assert_eq!(abi_number(CLONE_VM), abi_number(libc::CLONE_VM), "CLONE_VM");
        assert_eq!(abi_number(CLONE_VFORK), abi_number(libc::CLONE_VFORK), "CLONE_VFORK");
        assert_eq!(abi_number(CLONE_PIDFD), abi_number(libc::CLONE_PIDFD), "CLONE_PIDFD");
        assert_eq!(abi_number(CLONE_NEWUSER), abi_number(libc::CLONE_NEWUSER), "CLONE_NEWUSER");
        assert_eq!(abi_number(CLONE_NEWNET), abi_number(libc::CLONE_NEWNET), "CLONE_NEWNET");
        assert_eq!(abi_number(POSIX_FADV_WILLNEED), abi_number(libc::POSIX_FADV_WILLNEED), "POSIX_FADV_WILLNEED");
        assert_eq!(abi_number(MNT_DETACH), abi_number(libc::MNT_DETACH), "MNT_DETACH");
        assert_eq!(abi_number(PT_LOAD), abi_number(libc::PT_LOAD), "PT_LOAD");
        assert_eq!(abi_number(PF_R), abi_number(libc::PF_R), "PF_R");
        assert_eq!(abi_number(PF_X), abi_number(libc::PF_X), "PF_X");
        assert_eq!(abi_number(Namespaces::USER.bits()), abi_number(libc::CLONE_NEWUSER), "Namespaces::USER.bits()");
        assert_eq!(abi_number(Namespaces::NET.bits()), abi_number(libc::CLONE_NEWNET), "Namespaces::NET.bits()");
        assert_eq!(abi_number(FileAdvice::Normal.raw()), abi_number(libc::POSIX_FADV_NORMAL), "FileAdvice::Normal.raw()");
        assert_eq!(abi_number(FileAdvice::Random.raw()), abi_number(libc::POSIX_FADV_RANDOM), "FileAdvice::Random.raw()");
        assert_eq!(abi_number(FileAdvice::Sequential.raw()), abi_number(libc::POSIX_FADV_SEQUENTIAL), "FileAdvice::Sequential.raw()");
        assert_eq!(abi_number(FileAdvice::WillNeed.raw()), abi_number(libc::POSIX_FADV_WILLNEED), "FileAdvice::WillNeed.raw()");
        assert_eq!(abi_number(FileAdvice::DontNeed.raw()), abi_number(libc::POSIX_FADV_DONTNEED), "FileAdvice::DontNeed.raw()");
        assert_eq!(abi_number(FileAdvice::NoReuse.raw()), abi_number(libc::POSIX_FADV_NOREUSE), "FileAdvice::NoReuse.raw()");
        assert_eq!(abi_number(MountFlags::READ_ONLY.bits()), abi_number(libc::MS_RDONLY), "MountFlags::READ_ONLY.bits()");
        assert_eq!(abi_number(MountFlags::NO_SUID.bits()), abi_number(libc::MS_NOSUID), "MountFlags::NO_SUID.bits()");
        assert_eq!(abi_number(MountFlags::NO_DEV.bits()), abi_number(libc::MS_NODEV), "MountFlags::NO_DEV.bits()");
        assert_eq!(abi_number(MountFlags::NO_EXEC.bits()), abi_number(libc::MS_NOEXEC), "MountFlags::NO_EXEC.bits()");
        assert_eq!(abi_number(MountFlags::REMOUNT.bits()), abi_number(libc::MS_REMOUNT), "MountFlags::REMOUNT.bits()");
        assert_eq!(abi_number(MountFlags::BIND.bits()), abi_number(libc::MS_BIND), "MountFlags::BIND.bits()");
        assert_eq!(abi_number(MountFlags::RECURSIVE.bits()), abi_number(libc::MS_REC), "MountFlags::RECURSIVE.bits()");
        assert_eq!(abi_number(MountFlags::PRIVATE.bits()), abi_number(libc::MS_PRIVATE), "MountFlags::PRIVATE.bits()");
        assert_eq!(abi_number(UnmountFlags::FORCE.bits()), abi_number(libc::MNT_FORCE), "UnmountFlags::FORCE.bits()");
        assert_eq!(abi_number(UnmountFlags::DETACH.bits()), abi_number(libc::MNT_DETACH), "UnmountFlags::DETACH.bits()");
        assert_eq!(abi_number(UnmountFlags::EXPIRE.bits()), abi_number(libc::MNT_EXPIRE), "UnmountFlags::EXPIRE.bits()");
        assert_eq!(abi_number(UnmountFlags::NO_FOLLOW.bits()), abi_number(libc::UMOUNT_NOFOLLOW), "UnmountFlags::NO_FOLLOW.bits()");
        assert_eq!(abi_number(XattrFlags::CREATE.bits()), abi_number(libc::XATTR_CREATE), "XattrFlags::CREATE.bits()");
        assert_eq!(abi_number(XattrFlags::REPLACE.bits()), abi_number(libc::XATTR_REPLACE), "XattrFlags::REPLACE.bits()");
        assert_eq!(abi_number(RenameFlags::EXCL.bits()), abi_number(libc::RENAME_NOREPLACE), "RenameFlags::EXCL.bits()");
        assert_eq!(abi_number(RenameFlags::SWAP.bits()), abi_number(libc::RENAME_EXCHANGE), "RenameFlags::SWAP.bits()");
        assert_eq!(abi_number(AT_NULL), abi_number(libc::AT_NULL), "AT_NULL");
    }
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        assert_eq!(abi_number(HWCAP_ASIMD), abi_number(libc::HWCAP_ASIMD), "HWCAP_ASIMD");
        assert_eq!(abi_number(HWCAP_AES), abi_number(libc::HWCAP_AES), "HWCAP_AES");
        assert_eq!(abi_number(HWCAP_PMULL), abi_number(libc::HWCAP_PMULL), "HWCAP_PMULL");
        assert_eq!(abi_number(HWCAP_SHA1), abi_number(libc::HWCAP_SHA1), "HWCAP_SHA1");
        assert_eq!(abi_number(HWCAP_SHA2), abi_number(libc::HWCAP_SHA2), "HWCAP_SHA2");
        assert_eq!(abi_number(HWCAP_CRC32), abi_number(libc::HWCAP_CRC32), "HWCAP_CRC32");
        assert_eq!(abi_number(HWCAP_ATOMICS), abi_number(libc::HWCAP_ATOMICS), "HWCAP_ATOMICS");
        assert_eq!(abi_number(HWCAP_SHA3), abi_number(libc::HWCAP_SHA3), "HWCAP_SHA3");
        assert_eq!(abi_number(HWCAP_SHA512), abi_number(libc::HWCAP_SHA512), "HWCAP_SHA512");
        assert_eq!(abi_number(HWCAP_SVE), abi_number(libc::HWCAP_SVE), "HWCAP_SVE");
    }
    #[cfg(target_os = "macos")]
    {
        assert_eq!(abi_number(POSIX_SPAWN_SETSIGDEF), abi_number(libc::POSIX_SPAWN_SETSIGDEF), "POSIX_SPAWN_SETSIGDEF");
        assert_eq!(abi_number(POSIX_SPAWN_SETSIGMASK), abi_number(libc::POSIX_SPAWN_SETSIGMASK), "POSIX_SPAWN_SETSIGMASK");
        assert_eq!(abi_number(MNT_LOCAL), abi_number(libc::MNT_LOCAL), "MNT_LOCAL");
        assert_eq!(abi_number(MNT_IGNORE_OWNERSHIP), abi_number(libc::MNT_IGNORE_OWNERSHIP), "MNT_IGNORE_OWNERSHIP");
        assert_eq!(abi_number(ATTR_BIT_MAP_COUNT), abi_number(libc::ATTR_BIT_MAP_COUNT), "ATTR_BIT_MAP_COUNT");
        assert_eq!(abi_number(ATTR_CMN_NAME), abi_number(libc::ATTR_CMN_NAME), "ATTR_CMN_NAME");
        assert_eq!(abi_number(ATTR_CMN_DEVID), abi_number(libc::ATTR_CMN_DEVID), "ATTR_CMN_DEVID");
        assert_eq!(abi_number(ATTR_CMN_OBJTYPE), abi_number(libc::ATTR_CMN_OBJTYPE), "ATTR_CMN_OBJTYPE");
        assert_eq!(abi_number(ATTR_CMN_MODTIME), abi_number(libc::ATTR_CMN_MODTIME), "ATTR_CMN_MODTIME");
        assert_eq!(abi_number(ATTR_CMN_CHGTIME), abi_number(libc::ATTR_CMN_CHGTIME), "ATTR_CMN_CHGTIME");
        assert_eq!(abi_number(ATTR_CMN_ACCESSMASK), abi_number(libc::ATTR_CMN_ACCESSMASK), "ATTR_CMN_ACCESSMASK");
        assert_eq!(abi_number(ATTR_CMN_FILEID), abi_number(libc::ATTR_CMN_FILEID), "ATTR_CMN_FILEID");
        assert_eq!(abi_number(ATTR_CMN_RETURNED_ATTRS), abi_number(libc::ATTR_CMN_RETURNED_ATTRS), "ATTR_CMN_RETURNED_ATTRS");
        assert_eq!(abi_number(ATTR_DIR_DATALENGTH), abi_number(libc::ATTR_DIR_DATALENGTH), "ATTR_DIR_DATALENGTH");
        assert_eq!(abi_number(ATTR_FILE_DATALENGTH), abi_number(libc::ATTR_FILE_DATALENGTH), "ATTR_FILE_DATALENGTH");
        assert_eq!(abi_number(THREAD_BASIC_INFO), abi_number(libc::THREAD_BASIC_INFO), "THREAD_BASIC_INFO");
        assert_eq!(abi_number(THREAD_BASIC_INFO_COUNT), abi_number(libc::THREAD_BASIC_INFO_COUNT), "THREAD_BASIC_INFO_COUNT");
        assert_eq!(abi_number(TH_STATE_RUNNING), abi_number(libc::TH_STATE_RUNNING), "TH_STATE_RUNNING");
        assert_eq!(abi_number(MACH_TASK_BASIC_INFO), abi_number(libc::MACH_TASK_BASIC_INFO), "MACH_TASK_BASIC_INFO");
        assert_eq!(abi_number(MACH_TASK_BASIC_INFO_COUNT), abi_number(libc::MACH_TASK_BASIC_INFO_COUNT), "MACH_TASK_BASIC_INFO_COUNT");
        assert_eq!(abi_number(PROC_PIDLISTFDS), abi_number(libc::PROC_PIDLISTFDS), "PROC_PIDLISTFDS");
        assert_eq!(abi_number(PROC_PIDTASKINFO), abi_number(libc::PROC_PIDTASKINFO), "PROC_PIDTASKINFO");
        assert_eq!(abi_number(PROX_FDTYPE_VNODE), abi_number(libc::PROX_FDTYPE_VNODE), "PROX_FDTYPE_VNODE");
        assert_eq!(abi_number(PROX_FDTYPE_SOCKET), abi_number(libc::PROX_FDTYPE_SOCKET), "PROX_FDTYPE_SOCKET");
        assert_eq!(abi_number(VM_FLAGS_SUPERPAGE_SIZE_2MB), abi_number(libc::VM_FLAGS_SUPERPAGE_SIZE_2MB), "VM_FLAGS_SUPERPAGE_SIZE_2MB");
        // Read libc's actual discriminants. A local numeric match would defeat the ABI comparison.
        let qos = |class: libc::qos_class_t| class as i64;
        assert_eq!(abi_number(QOS_CLASS_USER_INTERACTIVE), qos(libc::qos_class_t::QOS_CLASS_USER_INTERACTIVE), "QOS_CLASS_USER_INTERACTIVE");
        assert_eq!(abi_number(QOS_CLASS_USER_INITIATED), qos(libc::qos_class_t::QOS_CLASS_USER_INITIATED), "QOS_CLASS_USER_INITIATED");
        assert_eq!(abi_number(QOS_CLASS_DEFAULT), qos(libc::qos_class_t::QOS_CLASS_DEFAULT), "QOS_CLASS_DEFAULT");
        assert_eq!(abi_number(QOS_CLASS_UTILITY), qos(libc::qos_class_t::QOS_CLASS_UTILITY), "QOS_CLASS_UTILITY");
        assert_eq!(abi_number(QOS_CLASS_BACKGROUND), qos(libc::qos_class_t::QOS_CLASS_BACKGROUND), "QOS_CLASS_BACKGROUND");
        assert_eq!(abi_number(QOS_CLASS_UNSPECIFIED), qos(libc::qos_class_t::QOS_CLASS_UNSPECIFIED), "QOS_CLASS_UNSPECIFIED");
        assert_eq!(abi_number(XATTR_CREATE), abi_number(libc::XATTR_CREATE), "XATTR_CREATE");
        assert_eq!(abi_number(XATTR_REPLACE), abi_number(libc::XATTR_REPLACE), "XATTR_REPLACE");
        assert_eq!(abi_number(RenameFlags::SWAP.bits()), abi_number(libc::RENAME_SWAP), "RenameFlags::SWAP.bits()");
        assert_eq!(abi_number(RenameFlags::EXCL.bits()), abi_number(libc::RENAME_EXCL), "RenameFlags::EXCL.bits()");
    }
}

/// Every `libc::E*` this module's doc maps, at libc's number on this target.
#[test]
fn the_error_numbers_are_libcs() {
    let pairs: &[(Errno, c_int)] = &[
        (Errno::Perm, libc::EPERM), (Errno::NoEnt, libc::ENOENT), (Errno::Srch, libc::ESRCH),
        (Errno::Intr, libc::EINTR), (Errno::Io, libc::EIO), (Errno::Nxio, libc::ENXIO),
        (Errno::BadF, libc::EBADF), (Errno::Child, libc::ECHILD), (Errno::Again, libc::EAGAIN),
        (Errno::Again, libc::EWOULDBLOCK), (Errno::NoMem, libc::ENOMEM), (Errno::Acces, libc::EACCES),
        (Errno::Fault, libc::EFAULT), (Errno::Busy, libc::EBUSY), (Errno::Exist, libc::EEXIST),
        (Errno::XDev, libc::EXDEV), (Errno::NoDev, libc::ENODEV), (Errno::NotDir, libc::ENOTDIR),
        (Errno::IsDir, libc::EISDIR), (Errno::Inval, libc::EINVAL), (Errno::NFile, libc::ENFILE),
        (Errno::MFile, libc::EMFILE), (Errno::NoTty, libc::ENOTTY), (Errno::FBig, libc::EFBIG),
        (Errno::NoSpc, libc::ENOSPC), (Errno::Pipe, libc::EPIPE), (Errno::Range, libc::ERANGE),
        (Errno::NameTooLong, libc::ENAMETOOLONG), (Errno::NoSys, libc::ENOSYS),
        (Errno::Loop, libc::ELOOP), (Errno::OpNotSupp, libc::EOPNOTSUPP),
        (Errno::NetDown, libc::ENETDOWN), (Errno::NetUnreach, libc::ENETUNREACH),
        (Errno::ConnAborted, libc::ECONNABORTED), (Errno::ConnReset, libc::ECONNRESET),
        (Errno::NoBufs, libc::ENOBUFS), (Errno::NotConn, libc::ENOTCONN),
        (Errno::TimedOut, libc::ETIMEDOUT), (Errno::HostUnreach, libc::EHOSTUNREACH),
        (Errno::Already, libc::EALREADY), (Errno::InProgress, libc::EINPROGRESS),
        (Errno::Stale, libc::ESTALE), (Errno::Canceled, libc::ECANCELED),
        (Errno::NoData, libc::ENODATA), (Errno::Proto, libc::EPROTO),
        (Errno::NoProtoOpt, libc::ENOPROTOOPT), (Errno::HostDown, libc::EHOSTDOWN),
        // Lane D2's rows.
        (Errno::TooBig, libc::E2BIG), (Errno::NoExec, libc::ENOEXEC), (Errno::TxtBsy, libc::ETXTBSY),
        (Errno::SPipe, libc::ESPIPE), (Errno::RoFs, libc::EROFS), (Errno::MLink, libc::EMLINK),
        (Errno::Deadlk, libc::EDEADLK), (Errno::NoLck, libc::ENOLCK), (Errno::NotEmpty, libc::ENOTEMPTY),
        (Errno::Overflow, libc::EOVERFLOW), (Errno::NotSock, libc::ENOTSOCK), (Errno::MsgSize, libc::EMSGSIZE),
        (Errno::ProtoNoSupport, libc::EPROTONOSUPPORT), (Errno::AfNoSupport, libc::EAFNOSUPPORT),
        (Errno::AddrInUse, libc::EADDRINUSE), (Errno::AddrNotAvail, libc::EADDRNOTAVAIL),
        (Errno::IsConn, libc::EISCONN), (Errno::ConnRefused, libc::ECONNREFUSED), (Errno::DQuot, libc::EDQUOT),
    ];
    for &(ours, theirs) in pairs {
        assert_eq!(c_int::from(ours.raw()), theirs, "{}", ours.name());
        assert_eq!(Errno::from_raw(u16::try_from(theirs).expect("errno")), ours, "{}", ours.name());
    }
    #[cfg(target_os = "linux")]
    {
        assert_eq!(c_int::from(Errno::NoNet.raw()), libc::ENONET);
        // Linux's ENOTSUP is EOPNOTSUPP's number: it reads as `OpNotSupp`.
        assert_eq!(Errno::from_raw(u16::try_from(libc::ENOTSUP).expect("errno")), Errno::OpNotSupp);
        assert_eq!(c_int::from(crate::linux::ETIME.raw()), libc::ETIME);
    }
    #[cfg(target_os = "macos")]
    assert_eq!(c_int::from(Errno::NotSup.raw()), libc::ENOTSUP);
}

/// The status macros agree with libc's on every low 16 bits (the bits they read).
#[test]
fn the_status_macros_are_libcs() {
    for status in 0..=0xffff_i32 {
        assert_eq!(WIFEXITED(status), libc::WIFEXITED(status), "WIFEXITED({status:#x})");
        assert_eq!(WIFSIGNALED(status), libc::WIFSIGNALED(status), "WIFSIGNALED({status:#x})");
        if WIFEXITED(status) {
            assert_eq!(WEXITSTATUS(status), libc::WEXITSTATUS(status), "WEXITSTATUS({status:#x})");
        }
        if WIFSIGNALED(status) {
            assert_eq!(WTERMSIG(status), libc::WTERMSIG(status), "WTERMSIG({status:#x})");
        }
    }
}

/// The device-number macros agree with libc's.
#[test]
fn the_device_numbers_are_libcs() {
    #[cfg(target_os = "linux")]
    for (ma, mi) in [(0u32, 0u32), (8, 1), (259, 3), (0xfff, 0xff), (0x1000, 0x100), (0xffff_ffff, 0xffff_ffff)] {
        let dev = makedev(ma, mi);
        assert_eq!(dev, libc::makedev(ma, mi));
        assert_eq!((major(dev), minor(dev)), (libc::major(dev), libc::minor(dev)));
        assert_eq!((major(dev), minor(dev)), (ma, mi));
    }
    #[cfg(target_os = "macos")]
    for (ma, mi) in [(0i32, 0i32), (1, 4), (16, 0x12_3456), (0x7f, 0xff_ffff)] {
        let dev = makedev(ma, mi);
        assert_eq!(dev, libc::makedev(ma, mi));
        assert_eq!((major(dev), minor(dev)), (libc::major(dev), libc::minor(dev)));
    }
}

/// The declarations whose types are libc's, by coercion to libc's fn-pointer types. macOS:
/// on Linux nothing here is a C declaration (the kernel's calls are compared by what they
/// answer, below).
#[cfg(target_os = "macos")]
#[test]
fn the_signatures_are_libcs() {
    let _: unsafe extern "C" fn(libc::pid_t, *mut c_int, c_int) -> libc::pid_t = waitpid;
    let _: unsafe extern "C" fn() -> libc::pid_t = fork;
    let _: unsafe extern "C" fn(*const c_char, *const *const c_char) -> c_int = execv;
    let _: unsafe extern "C" fn(*const c_char, *const *const c_char, *const *const c_char) -> c_int = execve;
    let _: unsafe extern "C" fn(*const c_char) -> c_int = chdir;
    let _: unsafe extern "C" fn() -> c_int = pause;
    let _: unsafe extern "C" fn(*const c_char, libc::mode_t) -> c_int = mkfifo;
    let _: unsafe extern "C" fn(c_int, libc::uid_t, libc::gid_t) -> c_int = fchown;
    let _: unsafe extern "C" fn(*const c_char, *mut c_char) -> *mut c_char = realpath;
    let _: unsafe extern "C" fn(*mut f64, c_int) -> c_int = getloadavg;
    let _: unsafe extern "C" fn(priority_which_t, libc::id_t) -> c_int = getpriority;
    let _: unsafe extern "C" fn(priority_which_t, libc::id_t, c_int) -> c_int = setpriority;
    let _: unsafe extern "C" fn(*const c_char, *const c_char, u32) -> c_int = clonefile;
    let _: unsafe extern "C" fn(*const c_char, *const c_char, c_int) -> c_int = removexattr;
    let _: unsafe extern "C" fn(*mut posix_spawn_file_actions_t, c_int, c_int) -> c_int = posix_spawn_file_actions_adddup2;
    let _: [unsafe extern "C" fn(*const c_char) -> c_int; 2] = [unsetenv, libc::unsetenv];
}

#[cfg(target_os = "linux")]
#[test]
fn the_linux_signatures_are_libcs() {
    let _: [unsafe extern "C" fn(*const c_char) -> *mut c_char; 2] = [getenv, libc::getenv];
    let _: [unsafe extern "C" fn(*const c_char) -> c_int; 2] = [unsetenv, libc::unsetenv];
}

/// The kernel's calls answer what glibc's do: the nice value (glibc converts the kernel's
/// `20 - nice` too), the load averages (glibc reads `/proc/loadavg`, two decimals of the same
/// `avenrun`; a little apart, as time passes between the reads), `realpath` of `/proc/self/..`
/// and of `/`, and `statfs` of `/` (its kind and id).
#[cfg(target_os = "linux")]
#[test]
fn the_kernel_calls_answer_as_libcs() {
    // SAFETY: __errno_location returns this thread's writable errno. getpriority takes only scalars.
    let theirs = unsafe {
        *libc::__errno_location() = 0;
        libc::getpriority(libc::PRIO_PROCESS, 0)
    };
    assert_eq!(getpriority(PriorityOf::Process, 0), Ok(theirs));

    let ours = load_average().expect("sysinfo");
    let mut theirs = [0.0f64; 3];
    // SAFETY: three live doubles.
    assert_eq!(unsafe { libc::getloadavg(theirs.as_mut_ptr(), 3) }, 3);
    for (ours, theirs) in ours.iter().zip(theirs) {
        assert!((ours - theirs).abs() < 0.5, "load {ours} against libc's {theirs}");
    }

    for path in [c"/proc/self/..", c"/", c"/proc/self/fd/.."] {
        let mut room = [0u8; 4096];
        let ours = realpath(crate::Path::new(path), &mut room).expect("realpath");
        let mut resolved = [0u8; crate::u32_to_usize(libc::PATH_MAX.unsigned_abs())];
        // SAFETY: a NUL-terminated path and `PATH_MAX` bytes of room.
        let got = unsafe { libc::realpath(path.as_ptr(), resolved.as_mut_ptr().cast()) };
        assert!(!got.is_null(), "libc's realpath");
        let theirs = core::ffi::CStr::from_bytes_until_nul(&resolved).expect("terminated realpath");
        assert_eq!(ours, theirs.to_bytes(), "{path:?}");
    }
    assert_eq!(
        realpath(crate::Path::new(c"/no/such/blaze/path"), &mut [0u8; 64]),
        Err(RealPathError::Path(Errno::NoEnt)),
    );

    let ours = statfs(crate::Path::new(c"/")).expect("statfs");
    // SAFETY: zero bytes are a valid `libc::statfs`, which the call writes.
    let mut theirs: libc::statfs = unsafe { core::mem::zeroed() };
    // SAFETY: a NUL-terminated path and a live `statfs`.
    assert_eq!(unsafe { libc::statfs(c"/".as_ptr(), &raw mut theirs) }, 0);
    assert_eq!(ours.kind, abi_number(theirs.f_type));
}

/// `fork` on each system: whether this is the child. Linux's is the kernel's `clone(SIGCHLD)`.
///
/// # Safety
///
/// The child calls only what is async-signal-safe until it exits.
unsafe fn forked() -> Option<libc::pid_t> {
    // SAFETY: the caller restricts the child to async-signal-safe calls until exit.
    #[cfg(target_os = "linux")]
    return match unsafe { fork() }.expect("fork") {
        crate::linux::Cloned::Child => None,
        crate::linux::Cloned::Parent(pid) => Some(pid),
    };
    // SAFETY: the caller restricts the child to async-signal-safe calls until exit.
    #[cfg(target_os = "macos")]
    let child = unsafe { fork() };
    #[cfg(target_os = "macos")]
    assert!(child >= 0, "fork");
    #[cfg(target_os = "macos")]
    return (child != 0).then_some(child);
}

/// An interrupted wait leaves the child to be reaped.
fn reap(child: libc::pid_t) -> (libc::pid_t, WaitStatus) {
    loop {
        match wait_pid(child, WaitFlags::NONE) {
            Err(Errno::Intr) => {}
            result => return result.expect("waitpid").expect("a child"),
        }
    }
}

/// A child that exits 3 reads back as exited with 3 through [`wait_pid`], and one ended by
/// `SIGKILL` as signaled by 9; a pid with no child is [`Errno::Child`].
#[test]
fn a_child_is_waited_for() {
    // SAFETY: the child calls only `_exit`, which is async-signal-safe.
    let Some(child) = (unsafe { forked() }) else {
        // SAFETY: the child ends here.
        unsafe { libc::_exit(3) };
    };
    let (reaped, status) = reap(child);
    assert_eq!(reaped, child);
    assert_eq!(status.exit_code(), Some(3));
    assert_eq!(status.signal(), None);

    // SAFETY: the child only pauses or exits via raw exit_group on a Linux pause error.
    let Some(child) = (unsafe { forked() }) else {
        loop {
            #[cfg(target_os = "linux")]
            if pause() != Errno::Intr {
                crate::linux::exit_group(1);
            }
            // SAFETY: pause is async-signal-safe and takes no arguments.
            #[cfg(target_os = "macos")]
            unsafe {
                pause()
            };
        }
    };
    // SAFETY: a signal to the child just made.
    assert_eq!(unsafe { libc::kill(child, libc::SIGKILL) }, 0);
    let (_, status) = reap(child);
    assert_eq!(status.signal(), Some(libc::SIGKILL));

    assert_eq!(wait_pid(child, WaitFlags::NO_HANG), Err(Errno::Child));
}

/// `stat_fd` of `/` equals libc's `fstat` of it in the fields read, and `stat_at(fd, ".")`
/// names the same inode.
#[test]
fn stat_fd_is_libcs_fstat() {
    use crate::posix::io::{CWD, OpenFlags, openat};
    let flags = OpenFlags::READ.with(OpenFlags::DIRECTORY).with(OpenFlags::CLOSE_ON_EXEC);
    let dir = openat(CWD, crate::Path::new(c"/"), flags, 0).expect("open /");
    let ours = stat_fd(dir.fd()).expect("fstat");
    // SAFETY: zero bytes are a valid `libc::stat`, which the call writes.
    let mut theirs: libc::stat = unsafe { core::mem::zeroed() };
    // SAFETY: an open descriptor and a live `stat`.
    assert_eq!(unsafe { libc::fstat(dir.fd().raw(), &raw mut theirs) }, 0);
    assert_eq!((ours.st_dev, ours.st_ino, ours.st_mode), (theirs.st_dev, theirs.st_ino, theirs.st_mode));
    assert_eq!(ours.st_mode & S_IFMT, S_IFDIR);
    let at = stat_at(dir.fd(), crate::Path::new(c"."), 0).expect("fstatat");
    assert_eq!(at.st_ino, ours.st_ino);
}

/// `posix::signal::abort` ends a child by `SIGABRT` even where the child ignored the signal
/// first (the reset to the default before the second raise), and never as an exit.
#[test]
fn abort_ends_by_sigabrt_through_an_ignored_action() {
    use crate::posix::signal::{SIG_IGN, SIGABRT, abort, set_handler};
    // SAFETY: the child calls only `rt_sigaction`/`sigaction` and `abort`'s calls, all
    // async-signal-safe.
    let Some(child) = (unsafe { forked() }) else {
        // SAFETY: `SIG_IGN` is no handler, so no handler contract applies.
        let ignored = unsafe { set_handler(SIGABRT, SIG_IGN) };
        if ignored.is_err() {
            // SAFETY: the child ends here; 2 tells the parent the setup failed.
            unsafe { libc::_exit(2) };
        }
        abort();
    };
    let (_, status) = reap(child);
    assert_eq!(status.exit_code(), None, "the child exited instead of aborting");
    assert_eq!(status.signal(), Some(SIGABRT));
}

/// The one-path `sched_yield` answers on both systems, and is the system layer's own item
/// (the same function, not a second declaration).
#[test]
fn sched_yield_is_the_layers_own() {
    assert_eq!(sched_yield(), Ok(()));
    #[cfg(target_os = "linux")]
    let layers: fn() -> Result<(), Errno> = crate::linux::sched_yield;
    #[cfg(target_os = "macos")]
    let layers: fn() -> Result<(), Errno> = crate::macos::sched_yield;
    let exported: fn() -> Result<(), Errno> = sched_yield;
    assert!(core::ptr::fn_addr_eq(exported, layers));
}
