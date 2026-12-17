//! The `libc` crate as the oracle for this module: every `#[repr(C)]` type's size, alignment
//! and read offsets, every constant's value, the signatures that are the same types, and a few
//! calls made both ways (on Linux: our system calls against glibc's functions). Deleted with
//! the `libc` dev-dependency (D180).

use core::ffi::{c_char, c_int, c_long, c_void};
use core::mem::offset_of;

use super::{
    Dl_info, PTHREAD_COND_INITIALIZER, PTHREAD_MUTEX_INITIALIZER, RLIMIT_NOFILE, RLIM_INFINITY,
    RTLD_DEFAULT, RUSAGE_SELF, _SC_GETPW_R_SIZE_MAX, _SC_NPROCESSORS_ONLN, _SC_PAGESIZE, dlclose,
    dlerror, dlopen, geteuid, getpid, getppid, getsid, getuid, passwd, pthread_attr_t,
    pthread_cond_t, pthread_getspecific, pthread_key_delete, pthread_key_t, pthread_mutex_t,
    pthread_setspecific, pthread_t, resource_limit, rlim_t, rlimit, rusage, sysconf, system_name,
    this_thread_stack, thread_id, utsname,
};
#[cfg(any(target_os = "linux", all(target_os = "macos", target_arch = "aarch64")))]
use super::pthread_self;
#[cfg(target_os = "linux")]
use super::{
    CPU_SETSIZE, RTLD_GLOBAL, RTLD_LAZY, RTLD_LOCAL, RTLD_NOLOAD, RTLD_NOW, affinity, cpu_set_t,
    dl_phdr_info, dlsym, set_affinity, set_process_group,
};
#[cfg(target_os = "macos")]
use super::{
    AT_FDCWD, AT_REMOVEDIR, AT_SYMLINK_FOLLOW, AT_SYMLINK_NOFOLLOW, KERN_SUCCESS, RUSAGE_INFO_V4,
    RtldFlags, _CS_DARWIN_USER_TEMP_DIR, _SC_CLK_TCK, address_info, key_create, key_delete,
    mach_msg_type_number_t, mach_port_t, mach_task_basic_info, mach_task_self,
    proc_fd_list_capacity, proc_fd_socket_info, proc_fd_vnode_path, proc_fdinfo, proc_list_fds,
    proc_task_info, proc_taskinfo, rusage_info_v4, set_specific, setsid, symbol, sysctl_bytes,
    thread_basic_info, thread_flavor_t, vinfo_stat, vnode_info, vnode_info_path,
};
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
use super::{pthread_mach_thread_np, task_basic_info_self, thread_basic_info_of};
use crate::test_support::ok;
#[cfg(target_os = "macos")]
use crate::test_support::some;

use crate::posix::same_shape;

#[test]
fn the_layouts_are_libcs() {
    same_shape::<utsname, libc::utsname>();
    assert_eq!(offset_of!(utsname, sysname), offset_of!(libc::utsname, sysname), "utsname.sysname");
    assert_eq!(offset_of!(utsname, nodename), offset_of!(libc::utsname, nodename), "utsname.nodename");
    assert_eq!(offset_of!(utsname, release), offset_of!(libc::utsname, release), "utsname.release");
    assert_eq!(offset_of!(utsname, version), offset_of!(libc::utsname, version), "utsname.version");
    assert_eq!(offset_of!(utsname, machine), offset_of!(libc::utsname, machine), "utsname.machine");
    same_shape::<rlim_t, libc::rlim_t>();
    same_shape::<rlimit, libc::rlimit>();
    assert_eq!(offset_of!(rlimit, rlim_cur), offset_of!(libc::rlimit, rlim_cur), "rlimit.rlim_cur");
    assert_eq!(offset_of!(rlimit, rlim_max), offset_of!(libc::rlimit, rlim_max), "rlimit.rlim_max");
    same_shape::<rusage, libc::rusage>();
    // On macOS libc models pthread_t as an integer. Compare only its size and alignment.
    same_shape::<pthread_t, libc::pthread_t>();
    same_shape::<pthread_key_t, libc::pthread_key_t>();
    same_shape::<pthread_attr_t, libc::pthread_attr_t>();
    same_shape::<pthread_mutex_t, libc::pthread_mutex_t>();
    same_shape::<pthread_cond_t, libc::pthread_cond_t>();
    same_shape::<Dl_info, libc::Dl_info>();
    assert_eq!(offset_of!(Dl_info, dli_fname), offset_of!(libc::Dl_info, dli_fname), "Dl_info.dli_fname");
    assert_eq!(offset_of!(Dl_info, dli_fbase), offset_of!(libc::Dl_info, dli_fbase), "Dl_info.dli_fbase");
    assert_eq!(offset_of!(Dl_info, dli_sname), offset_of!(libc::Dl_info, dli_sname), "Dl_info.dli_sname");
    assert_eq!(offset_of!(Dl_info, dli_saddr), offset_of!(libc::Dl_info, dli_saddr), "Dl_info.dli_saddr");
    same_shape::<passwd, libc::passwd>();
    assert_eq!(offset_of!(passwd, pw_name), offset_of!(libc::passwd, pw_name), "passwd.pw_name");
    assert_eq!(offset_of!(passwd, pw_passwd), offset_of!(libc::passwd, pw_passwd), "passwd.pw_passwd");
    assert_eq!(offset_of!(passwd, pw_uid), offset_of!(libc::passwd, pw_uid), "passwd.pw_uid");
    assert_eq!(offset_of!(passwd, pw_gid), offset_of!(libc::passwd, pw_gid), "passwd.pw_gid");
    assert_eq!(offset_of!(passwd, pw_gecos), offset_of!(libc::passwd, pw_gecos), "passwd.pw_gecos");
    assert_eq!(offset_of!(passwd, pw_dir), offset_of!(libc::passwd, pw_dir), "passwd.pw_dir");
    assert_eq!(offset_of!(passwd, pw_shell), offset_of!(libc::passwd, pw_shell), "passwd.pw_shell");
}

#[cfg(target_os = "linux")]
#[test]
fn the_linux_layouts_are_libcs() {
    assert_eq!(offset_of!(utsname, domainname), offset_of!(libc::utsname, domainname), "utsname.domainname");
    same_shape::<cpu_set_t, libc::cpu_set_t>();
    same_shape::<dl_phdr_info, libc::dl_phdr_info>();
    assert_eq!(offset_of!(dl_phdr_info, dlpi_addr), offset_of!(libc::dl_phdr_info, dlpi_addr), "dl_phdr_info.dlpi_addr");
    assert_eq!(offset_of!(dl_phdr_info, dlpi_name), offset_of!(libc::dl_phdr_info, dlpi_name), "dl_phdr_info.dlpi_name");
    assert_eq!(offset_of!(dl_phdr_info, dlpi_phdr), offset_of!(libc::dl_phdr_info, dlpi_phdr), "dl_phdr_info.dlpi_phdr");
    assert_eq!(offset_of!(dl_phdr_info, dlpi_phnum), offset_of!(libc::dl_phdr_info, dlpi_phnum), "dl_phdr_info.dlpi_phnum");
    assert_eq!(offset_of!(dl_phdr_info, dlpi_adds), offset_of!(libc::dl_phdr_info, dlpi_adds), "dl_phdr_info.dlpi_adds");
    assert_eq!(offset_of!(dl_phdr_info, dlpi_subs), offset_of!(libc::dl_phdr_info, dlpi_subs), "dl_phdr_info.dlpi_subs");
    assert_eq!(
        offset_of!(dl_phdr_info, dlpi_tls_modid),
        offset_of!(libc::dl_phdr_info, dlpi_tls_modid),
        "dl_phdr_info.dlpi_tls_modid",
    );
    assert_eq!(
        offset_of!(dl_phdr_info, dlpi_tls_data),
        offset_of!(libc::dl_phdr_info, dlpi_tls_data),
        "dl_phdr_info.dlpi_tls_data",
    );
    assert_eq!(RTLD_DEFAULT, libc::RTLD_DEFAULT);
}

#[cfg(target_os = "macos")]
#[test]
fn the_macos_layouts_are_libcs() {
    assert_eq!(offset_of!(passwd, pw_change), offset_of!(libc::passwd, pw_change), "passwd.pw_change");
    assert_eq!(offset_of!(passwd, pw_class), offset_of!(libc::passwd, pw_class), "passwd.pw_class");
    assert_eq!(offset_of!(passwd, pw_expire), offset_of!(libc::passwd, pw_expire), "passwd.pw_expire");
    same_shape::<mach_port_t, libc::mach_port_t>();
    same_shape::<thread_flavor_t, libc::thread_flavor_t>();
    same_shape::<mach_msg_type_number_t, libc::mach_msg_type_number_t>();
    same_shape::<thread_basic_info, libc::thread_basic_info>();
    assert_eq!(
        offset_of!(thread_basic_info, user_time),
        offset_of!(libc::thread_basic_info, user_time),
        "thread_basic_info.user_time",
    );
    assert_eq!(
        offset_of!(thread_basic_info, system_time),
        offset_of!(libc::thread_basic_info, system_time),
        "thread_basic_info.system_time",
    );
    assert_eq!(
        offset_of!(thread_basic_info, cpu_usage),
        offset_of!(libc::thread_basic_info, cpu_usage),
        "thread_basic_info.cpu_usage",
    );
    assert_eq!(
        offset_of!(thread_basic_info, policy),
        offset_of!(libc::thread_basic_info, policy),
        "thread_basic_info.policy",
    );
    assert_eq!(
        offset_of!(thread_basic_info, run_state),
        offset_of!(libc::thread_basic_info, run_state),
        "thread_basic_info.run_state",
    );
    assert_eq!(offset_of!(thread_basic_info, flags), offset_of!(libc::thread_basic_info, flags), "thread_basic_info.flags");
    assert_eq!(
        offset_of!(thread_basic_info, suspend_count),
        offset_of!(libc::thread_basic_info, suspend_count),
        "thread_basic_info.suspend_count",
    );
    assert_eq!(
        offset_of!(thread_basic_info, sleep_time),
        offset_of!(libc::thread_basic_info, sleep_time),
        "thread_basic_info.sleep_time",
    );
    same_shape::<mach_task_basic_info, libc::mach_task_basic_info>();
    assert_eq!(
        offset_of!(mach_task_basic_info, virtual_size),
        offset_of!(libc::mach_task_basic_info, virtual_size),
        "mach_task_basic_info.virtual_size",
    );
    assert_eq!(
        offset_of!(mach_task_basic_info, resident_size),
        offset_of!(libc::mach_task_basic_info, resident_size),
        "mach_task_basic_info.resident_size",
    );
    assert_eq!(
        offset_of!(mach_task_basic_info, resident_size_max),
        offset_of!(libc::mach_task_basic_info, resident_size_max),
        "mach_task_basic_info.resident_size_max",
    );
    assert_eq!(
        offset_of!(mach_task_basic_info, user_time),
        offset_of!(libc::mach_task_basic_info, user_time),
        "mach_task_basic_info.user_time",
    );
    assert_eq!(
        offset_of!(mach_task_basic_info, system_time),
        offset_of!(libc::mach_task_basic_info, system_time),
        "mach_task_basic_info.system_time",
    );
    assert_eq!(
        offset_of!(mach_task_basic_info, policy),
        offset_of!(libc::mach_task_basic_info, policy),
        "mach_task_basic_info.policy",
    );
    assert_eq!(
        offset_of!(mach_task_basic_info, suspend_count),
        offset_of!(libc::mach_task_basic_info, suspend_count),
        "mach_task_basic_info.suspend_count",
    );
    same_shape::<proc_taskinfo, libc::proc_taskinfo>();
    assert_eq!(
        offset_of!(proc_taskinfo, pti_virtual_size),
        offset_of!(libc::proc_taskinfo, pti_virtual_size),
        "proc_taskinfo.pti_virtual_size",
    );
    assert_eq!(
        offset_of!(proc_taskinfo, pti_resident_size),
        offset_of!(libc::proc_taskinfo, pti_resident_size),
        "proc_taskinfo.pti_resident_size",
    );
    assert_eq!(
        offset_of!(proc_taskinfo, pti_total_user),
        offset_of!(libc::proc_taskinfo, pti_total_user),
        "proc_taskinfo.pti_total_user",
    );
    assert_eq!(
        offset_of!(proc_taskinfo, pti_total_system),
        offset_of!(libc::proc_taskinfo, pti_total_system),
        "proc_taskinfo.pti_total_system",
    );
    assert_eq!(
        offset_of!(proc_taskinfo, pti_threads_user),
        offset_of!(libc::proc_taskinfo, pti_threads_user),
        "proc_taskinfo.pti_threads_user",
    );
    assert_eq!(
        offset_of!(proc_taskinfo, pti_threads_system),
        offset_of!(libc::proc_taskinfo, pti_threads_system),
        "proc_taskinfo.pti_threads_system",
    );
    assert_eq!(
        offset_of!(proc_taskinfo, pti_policy),
        offset_of!(libc::proc_taskinfo, pti_policy),
        "proc_taskinfo.pti_policy",
    );
    assert_eq!(
        offset_of!(proc_taskinfo, pti_faults),
        offset_of!(libc::proc_taskinfo, pti_faults),
        "proc_taskinfo.pti_faults",
    );
    assert_eq!(
        offset_of!(proc_taskinfo, pti_threadnum),
        offset_of!(libc::proc_taskinfo, pti_threadnum),
        "proc_taskinfo.pti_threadnum",
    );
    assert_eq!(
        offset_of!(proc_taskinfo, pti_numrunning),
        offset_of!(libc::proc_taskinfo, pti_numrunning),
        "proc_taskinfo.pti_numrunning",
    );
    assert_eq!(
        offset_of!(proc_taskinfo, pti_priority),
        offset_of!(libc::proc_taskinfo, pti_priority),
        "proc_taskinfo.pti_priority",
    );
    same_shape::<proc_fdinfo, libc::proc_fdinfo>();
    assert_eq!(offset_of!(proc_fdinfo, proc_fd), offset_of!(libc::proc_fdinfo, proc_fd), "proc_fdinfo.proc_fd");
    assert_eq!(offset_of!(proc_fdinfo, proc_fdtype), offset_of!(libc::proc_fdinfo, proc_fdtype), "proc_fdinfo.proc_fdtype");
    same_shape::<rusage_info_v4, libc::rusage_info_v4>();
    // libc has the vnode answers, not the socket ones: those rest on mach.rs's const asserts
    // and on `this_process_lists_its_own_socket_and_file` reading real answers through them.
    same_shape::<vinfo_stat, libc::vinfo_stat>();
    assert_eq!(offset_of!(vinfo_stat, vst_dev), offset_of!(libc::vinfo_stat, vst_dev), "vinfo_stat.vst_dev");
    assert_eq!(offset_of!(vinfo_stat, vst_mode), offset_of!(libc::vinfo_stat, vst_mode), "vinfo_stat.vst_mode");
    assert_eq!(offset_of!(vinfo_stat, vst_nlink), offset_of!(libc::vinfo_stat, vst_nlink), "vinfo_stat.vst_nlink");
    assert_eq!(offset_of!(vinfo_stat, vst_ino), offset_of!(libc::vinfo_stat, vst_ino), "vinfo_stat.vst_ino");
    assert_eq!(offset_of!(vinfo_stat, vst_uid), offset_of!(libc::vinfo_stat, vst_uid), "vinfo_stat.vst_uid");
    assert_eq!(offset_of!(vinfo_stat, vst_gid), offset_of!(libc::vinfo_stat, vst_gid), "vinfo_stat.vst_gid");
    assert_eq!(offset_of!(vinfo_stat, vst_atime), offset_of!(libc::vinfo_stat, vst_atime), "vinfo_stat.vst_atime");
    assert_eq!(offset_of!(vinfo_stat, vst_mtime), offset_of!(libc::vinfo_stat, vst_mtime), "vinfo_stat.vst_mtime");
    assert_eq!(offset_of!(vinfo_stat, vst_ctime), offset_of!(libc::vinfo_stat, vst_ctime), "vinfo_stat.vst_ctime");
    assert_eq!(
        offset_of!(vinfo_stat, vst_birthtime),
        offset_of!(libc::vinfo_stat, vst_birthtime),
        "vinfo_stat.vst_birthtime",
    );
    assert_eq!(offset_of!(vinfo_stat, vst_size), offset_of!(libc::vinfo_stat, vst_size), "vinfo_stat.vst_size");
    assert_eq!(offset_of!(vinfo_stat, vst_blocks), offset_of!(libc::vinfo_stat, vst_blocks), "vinfo_stat.vst_blocks");
    assert_eq!(offset_of!(vinfo_stat, vst_blksize), offset_of!(libc::vinfo_stat, vst_blksize), "vinfo_stat.vst_blksize");
    assert_eq!(offset_of!(vinfo_stat, vst_flags), offset_of!(libc::vinfo_stat, vst_flags), "vinfo_stat.vst_flags");
    assert_eq!(offset_of!(vinfo_stat, vst_gen), offset_of!(libc::vinfo_stat, vst_gen), "vinfo_stat.vst_gen");
    assert_eq!(offset_of!(vinfo_stat, vst_rdev), offset_of!(libc::vinfo_stat, vst_rdev), "vinfo_stat.vst_rdev");
    assert_eq!(offset_of!(vinfo_stat, vst_qspare), offset_of!(libc::vinfo_stat, vst_qspare), "vinfo_stat.vst_qspare");
    same_shape::<vnode_info, libc::vnode_info>();
    assert_eq!(offset_of!(vnode_info, vi_stat), offset_of!(libc::vnode_info, vi_stat), "vnode_info.vi_stat");
    assert_eq!(offset_of!(vnode_info, vi_type), offset_of!(libc::vnode_info, vi_type), "vnode_info.vi_type");
    assert_eq!(offset_of!(vnode_info, vi_pad), offset_of!(libc::vnode_info, vi_pad), "vnode_info.vi_pad");
    assert_eq!(offset_of!(vnode_info, vi_fsid), offset_of!(libc::vnode_info, vi_fsid), "vnode_info.vi_fsid");
    same_shape::<vnode_info_path, libc::vnode_info_path>();
    assert_eq!(offset_of!(vnode_info_path, vip_vi), offset_of!(libc::vnode_info_path, vip_vi), "vnode_info_path.vip_vi");
    assert_eq!(
        offset_of!(vnode_info_path, vip_path),
        offset_of!(libc::vnode_info_path, vip_path),
        "vnode_info_path.vip_path",
    );
}

/// The libproc descriptor calls exist (the test links and calls each) and read this process's
/// own answers: a listening loopback TCP socket at its port in `LISTEN`, and `/bin/sh` (a
/// regular file under SIP on every macOS, at that path) as a regular vnode at its path. A
/// descriptor that is not open answers `EBADF`, a pid that is no process `ESRCH`.
#[cfg(target_os = "macos")]
#[test]
fn this_process_lists_its_own_socket_and_file() {
    use crate::posix::io::{CWD, OpenFlags, OwnedFd, openat};
    use crate::posix::net::{AF_INET, SOCK_STREAM, bind, getsockname, in_addr, listen, sockaddr_in, sockaddr_storage, socket};
    use crate::posix::proc::{PROX_FDTYPE_SOCKET, PROX_FDTYPE_VNODE, VREG};
    use crate::{Errno, Path};

    let raw = ok(socket(AF_INET, SOCK_STREAM, 0));
    // SAFETY: `socket` just returned this descriptor to this test alone.
    let listener = unsafe { OwnedFd::from_raw(raw.raw()) };
    let loopback = sockaddr_in {
        sin_len: 16,
        sin_family: 2,
        sin_port: 0,
        sin_addr: in_addr { s_addr: u32::from_ne_bytes([127, 0, 0, 1]) },
        sin_zero: [0; 8],
    };
    let mut at = sockaddr_storage::ZERO;
    // SAFETY: storage is exclusive, large and aligned enough for the padding-free IPv4
    // record. Every bit pattern is valid for the underlying integer fields.
    unsafe { core::ptr::from_mut(&mut at).cast::<sockaddr_in>().write(loopback) };
    ok(bind(listener.fd(), &at, 16));
    ok(listen(listener.fd(), 1));
    let (bound, len) = ok(getsockname(listener.fd()));
    assert_eq!(ok(usize::try_from(len)), size_of::<sockaddr_in>());
    assert_eq!(c_int::from(bound.ss_family), AF_INET);
    // SAFETY: bound contains a complete IPv4 address and storage is aligned for sockaddr_in.
    let port = u16::from_be(unsafe { core::ptr::from_ref(&bound).cast::<sockaddr_in>().read() }.sin_port);
    let file = ok(openat(CWD, Path::new(c"/bin/sh"), OpenFlags::READ, 0));
    let pid = getpid();

    let capacity = ok(proc_fd_list_capacity(pid));
    let mut fds = [proc_fdinfo::default(); 4096];
    assert!(capacity <= fds.len(), "{capacity} descriptors");
    let listed = ok(proc_list_fds(pid, &mut fds));
    let fds = &fds[..listed];
    let socket = some(fds.iter().find(|fd| fd.proc_fd == listener.fd().raw()));
    assert_eq!(socket.proc_fdtype, PROX_FDTYPE_SOCKET);
    let held = some(fds.iter().find(|fd| fd.proc_fd == file.fd().raw()));
    assert_eq!(held.proc_fdtype, PROX_FDTYPE_VNODE);

    let info = ok(proc_fd_socket_info(pid, listener.fd().raw()));
    let tcp = some(info.psi.tcp());
    assert_eq!(tcp.tcpsi_state, 1, "TCPS_LISTEN");
    assert_eq!(u16::from_be(ok(u16::try_from(tcp.tcpsi_ini.insi_lport))), port);
    assert_ne!(tcp.tcpsi_ini.insi_vflag & crate::posix::proc::INI_IPV4, 0);
    assert_eq!(tcp.tcpsi_ini.insi_laddr[12..], [127, 0, 0, 1]);
    assert_eq!(info.psi.soi_protocol, 6, "IPPROTO_TCP");
    assert_eq!(info.psi.soi_family, AF_INET);

    let vnode = ok(proc_fd_vnode_path(pid, file.fd().raw()));
    assert_eq!(vnode.pvip.vip_vi.vi_type, VREG);
    assert_eq!(vnode.pvip.path(), b"/bin/sh");

    drop(file);
    drop(listener);
    // A descriptor past every table (a closed one could be reopened by a parallel test).
    assert_eq!(proc_fd_vnode_path(pid, i32::MAX).map(|_| ()), Err(Errno::BadF));
    assert_eq!(proc_fd_socket_info(pid, i32::MAX).map(|_| ()), Err(Errno::BadF));
    // `i32::MAX` is above every pid macOS hands out (`PID_MAX` is 99999).
    assert_eq!(proc_fd_list_capacity(i32::MAX), Err(Errno::Srch));
}

#[test]
fn the_initializers_are_libcs() {
    type MutexBytes = [u8; size_of::<pthread_mutex_t>()];
    type CondBytes = [u8; size_of::<pthread_cond_t>()];
    // SAFETY: both implementations initialize the full byte arrays on Linux and a
    // 64-bit signature followed by full byte arrays on Darwin, with no padding.
    unsafe {
        assert_eq!(
            core::mem::transmute::<pthread_mutex_t, MutexBytes>(PTHREAD_MUTEX_INITIALIZER),
            core::mem::transmute::<libc::pthread_mutex_t, MutexBytes>(libc::PTHREAD_MUTEX_INITIALIZER),
        );
        assert_eq!(
            core::mem::transmute::<pthread_cond_t, CondBytes>(PTHREAD_COND_INITIALIZER),
            core::mem::transmute::<libc::pthread_cond_t, CondBytes>(libc::PTHREAD_COND_INITIALIZER),
        );
    }
}

#[test]
fn the_constants_are_libcs() {
    assert_eq!(_SC_PAGESIZE, libc::_SC_PAGESIZE);
    assert_eq!(_SC_NPROCESSORS_ONLN, libc::_SC_NPROCESSORS_ONLN);
    // glibc's `RLIMIT_*` is an `unsigned int` enum; compared by value.
    assert_eq!(i64::from(RLIMIT_NOFILE), i64::from(libc::RLIMIT_NOFILE));
    assert_eq!(RLIM_INFINITY, libc::RLIM_INFINITY);
    assert_eq!(RUSAGE_SELF, libc::RUSAGE_SELF);
}

#[cfg(target_os = "linux")]
#[test]
fn the_linux_constants_are_libcs() {
    use crate::linux::host::Resource;
    assert_eq!(CPU_SETSIZE, ok(usize::try_from(libc::CPU_SETSIZE)));
    assert_eq!(RTLD_LAZY, libc::RTLD_LAZY);
    assert_eq!(RTLD_NOW, libc::RTLD_NOW);
    assert_eq!(RTLD_NOLOAD, libc::RTLD_NOLOAD);
    assert_eq!(RTLD_LOCAL, libc::RTLD_LOCAL);
    assert_eq!(RTLD_GLOBAL, libc::RTLD_GLOBAL);
    assert_eq!(_SC_GETPW_R_SIZE_MAX, libc::_SC_GETPW_R_SIZE_MAX);
    // The `*at` numbers blaze-sys's Linux wrappers already carry.
    assert_eq!(crate::linux::CWD.raw(), libc::AT_FDCWD);
    let resources: &[(Resource, u32, &str)] = &[
        (Resource::CPU, ok(u32::try_from(libc::RLIMIT_CPU)), "RLIMIT_CPU"),
        (Resource::FSIZE, ok(u32::try_from(libc::RLIMIT_FSIZE)), "RLIMIT_FSIZE"),
        (Resource::DATA, ok(u32::try_from(libc::RLIMIT_DATA)), "RLIMIT_DATA"),
        (Resource::STACK, ok(u32::try_from(libc::RLIMIT_STACK)), "RLIMIT_STACK"),
        (Resource::CORE, ok(u32::try_from(libc::RLIMIT_CORE)), "RLIMIT_CORE"),
        (Resource::NPROC, ok(u32::try_from(libc::RLIMIT_NPROC)), "RLIMIT_NPROC"),
        (Resource::NOFILE, ok(u32::try_from(libc::RLIMIT_NOFILE)), "RLIMIT_NOFILE"),
        (Resource::MEMLOCK, ok(u32::try_from(libc::RLIMIT_MEMLOCK)), "RLIMIT_MEMLOCK"),
        (Resource::AS, ok(u32::try_from(libc::RLIMIT_AS)), "RLIMIT_AS"),
    ];
    for &(ours, libcs, name) in resources {
        assert_eq!(ours.0, libcs, "{name}");
    }
}

#[cfg(target_os = "macos")]
#[test]
fn the_macos_constants_are_libcs() {
    assert_eq!(RTLD_DEFAULT, libc::RTLD_DEFAULT);
    assert_eq!(RtldFlags::LAZY.bits(), libc::RTLD_LAZY);
    assert_eq!(RtldFlags::NOW.bits(), libc::RTLD_NOW);
    assert_eq!(RtldFlags::LOCAL.bits(), libc::RTLD_LOCAL);
    assert_eq!(RtldFlags::GLOBAL.bits(), libc::RTLD_GLOBAL);
    assert_eq!(RtldFlags::NOLOAD.bits(), libc::RTLD_NOLOAD);
    assert_eq!(_SC_CLK_TCK, libc::_SC_CLK_TCK);
    assert_eq!(_SC_GETPW_R_SIZE_MAX, libc::_SC_GETPW_R_SIZE_MAX);
    assert_eq!(_CS_DARWIN_USER_TEMP_DIR, libc::_CS_DARWIN_USER_TEMP_DIR);
    assert_eq!(AT_FDCWD, libc::AT_FDCWD);
    assert_eq!(AT_SYMLINK_NOFOLLOW, libc::AT_SYMLINK_NOFOLLOW);
    assert_eq!(AT_SYMLINK_FOLLOW, libc::AT_SYMLINK_FOLLOW);
    assert_eq!(AT_REMOVEDIR, libc::AT_REMOVEDIR);
    assert_eq!(KERN_SUCCESS, libc::KERN_SUCCESS);
    assert_eq!(RUSAGE_INFO_V4, libc::RUSAGE_INFO_V4);
}

#[cfg(target_os = "macos")]
#[test]
fn the_signatures_are_libcs() {
    // Each declaration as a pointer of the C type, and libc's as the same pointer: a type that
    // differs fails to compile here. libc's macOS `pthread_t` is a `uintptr_t`; ours is the
    // header's pointer, so the calls that take one are not compared.
    let _: [unsafe extern "C" fn(pthread_key_t) -> c_int; 2] = [pthread_key_delete, libc::pthread_key_delete];
    let _: [unsafe extern "C" fn(pthread_key_t) -> *mut c_void; 2] = [pthread_getspecific, libc::pthread_getspecific];
    let _: [unsafe extern "C" fn(pthread_key_t, *const c_void) -> c_int; 2] = [pthread_setspecific, libc::pthread_setspecific];
    let _: [unsafe extern "C" fn(c_int) -> c_long; 2] = [sysconf, libc::sysconf];
    let _: [unsafe extern "C" fn() -> *mut c_char; 2] = [dlerror, libc::dlerror];
    let _: [unsafe extern "C" fn(*mut c_void) -> c_int; 2] = [dlclose, libc::dlclose];
    let _: [unsafe extern "C" fn(*const c_char, c_int) -> *mut c_void; 2] = [dlopen, libc::dlopen];
    let _: [unsafe extern "C" fn() -> crate::posix::types::pid_t; 2] = [getppid, libc::getppid];
    let _: [unsafe extern "C" fn() -> crate::posix::types::pid_t; 2] = [setsid, libc::setsid];
    let _: [unsafe extern "C" fn() -> crate::posix::types::uid_t; 2] = [getuid, libc::getuid];
}

#[cfg(target_os = "linux")]
#[test]
fn the_linux_signatures_are_libcs() {
    let _: [unsafe extern "C" fn() -> pthread_t; 2] = [pthread_self, libc::pthread_self];
    let _: [unsafe extern "C" fn(pthread_key_t) -> c_int; 2] = [pthread_key_delete, libc::pthread_key_delete];
    let _: [unsafe extern "C" fn(pthread_key_t) -> *mut c_void; 2] = [pthread_getspecific, libc::pthread_getspecific];
    let _: [unsafe extern "C" fn(pthread_key_t, *const c_void) -> c_int; 2] =
        [pthread_setspecific, libc::pthread_setspecific];
    let _: [unsafe extern "C" fn(c_int) -> c_long; 2] = [sysconf, libc::sysconf];
    let _: [unsafe extern "C" fn(*mut c_void, *const c_char) -> *mut c_void; 2] = [dlsym, libc::dlsym];
    let _: [unsafe extern "C" fn(*const c_char, c_int) -> *mut c_void; 2] = [dlopen, libc::dlopen];
    let _: [unsafe extern "C" fn() -> *mut c_char; 2] = [dlerror, libc::dlerror];
    let _: [unsafe extern "C" fn(*mut c_void) -> c_int; 2] = [dlclose, libc::dlclose];
}

#[test]
fn the_calls_agree_with_libcs() {
    // SAFETY: the ID queries take scalars only. rlimit and utsname contain only integers
    // and arrays, valid at zero. Both outputs are exclusive and checked before comparison.
    unsafe {
        assert_eq!(getppid(), libc::getppid());
        assert_eq!(getuid(), libc::getuid());
        assert_eq!(geteuid(), libc::geteuid());
        assert_eq!(getpid(), libc::getpid());
        assert_eq!(getsid(0), Ok(libc::getsid(0)));

        let mut theirs: libc::rlimit = core::mem::zeroed();
        assert_eq!(libc::getrlimit(libc::RLIMIT_NOFILE, &raw mut theirs), 0);
        let ours = ok(resource_limit(RLIMIT_NOFILE));
        assert_eq!((ours.rlim_cur, ours.rlim_max), (theirs.rlim_cur, theirs.rlim_max));

        let mut theirs: libc::utsname = core::mem::zeroed();
        assert_eq!(libc::uname(&raw mut theirs), 0);
        let ours = ok(system_name());
        // Linux's fields are bytes, libc's `c_char` (signed on x86-64): compared as bytes.
        assert_eq!(ours.sysname.map(|c| c.to_ne_bytes()), theirs.sysname.map(|c| c.to_ne_bytes()));
        assert_eq!(ours.release.map(|c| c.to_ne_bytes()), theirs.release.map(|c| c.to_ne_bytes()));
        assert_eq!(ours.machine.map(|c| c.to_ne_bytes()), theirs.machine.map(|c| c.to_ne_bytes()));
    }
}

#[cfg(target_os = "linux")]
#[test]
fn the_linux_calls_agree_with_libcs() {
    use crate::Errno;
    use crate::linux::host;
    // SAFETY: each libc call takes numbers and no memory.
    unsafe {
        assert_eq!(host::getpgid(0), Ok(libc::getpgid(0)));
        assert_eq!(host::getsid(0), Ok(libc::getsid(0)));
    }
    let (cpu, _node) = ok(host::getcpu());
    assert!(ok(usize::try_from(cpu)) < CPU_SETSIZE);
    // A negative group is refused before anything changes, the same as glibc's `setpgid`.
    assert_eq!(set_process_group(0, -1), Err(Errno::Inval));
    // A limit set to what it already is changes nothing and reads back the same.
    let now = ok(host::prlimit64(0, host::Resource::NOFILE, None));
    assert_eq!(host::prlimit64(0, host::Resource::NOFILE, Some(&now)), Ok(now));
    assert_eq!(resource_limit(-1), Err(Errno::Inval));
}

#[cfg(target_os = "macos")]
#[test]
fn a_key_holds_this_threads_value() {
    assert_eq!(key_delete(pthread_key_t::MAX), Err(crate::Errno::Inval));
    let key = ok(key_create(None));
    let local = 0x5eed_usize;
    let value = core::ptr::from_ref(&local).cast::<c_void>();
    // SAFETY: `key` is live, and has no destructor to be called with `value`.
    let set = unsafe { set_specific(key, value) };
    // SAFETY: the key remains allocated and the local still lives.
    let current = unsafe { pthread_getspecific(key) }.cast_const();
    let other = std::thread::Builder::new().spawn(move || {
        // SAFETY: the key remains allocated until after join. This thread has no value.
        unsafe { pthread_getspecific(key) }.is_null()
    }).map(|thread| thread.join());
    ok(key_delete(key));
    ok(set);
    assert_eq!(current, value);
    assert!(ok(ok(other)));
}

#[test]
fn the_stack_holds_a_local() {
    let local = 0u8;
    let at = (&raw const local).addr();
    let stack = ok(this_thread_stack());
    assert!(stack.low < at && at < stack.high, "{at:#x} outside {stack:x?}");
}

#[test]
fn the_thread_id_is_the_systems() {
    #[cfg(target_os = "linux")]
    // SAFETY: `gettid` takes nothing and cannot fail.
    let theirs = ok(u64::try_from(unsafe { libc::gettid() }));
    #[cfg(target_os = "macos")]
    let theirs = {
        let mut id = 0u64;
        // SAFETY: a null thread is the calling one; `id` is a live local.
        assert_eq!(unsafe { libc::pthread_threadid_np(0, &raw mut id) }, 0);
        id
    };
    assert_eq!(thread_id(), theirs);
}

#[cfg(target_os = "macos")]
#[test]
fn the_loader_finds_what_is_loaded() {
    // SAFETY: `RTLD_DEFAULT` is a handle every system has.
    let found = some(unsafe { symbol(RTLD_DEFAULT, c"getpid") });
    let info = some(address_info(found.as_ptr()));
    assert!(!info.dli_fname.is_null());
    // SAFETY: RTLD_DEFAULT is valid for lookups even when the symbol does not exist.
    assert!(unsafe { symbol(RTLD_DEFAULT, c"blaze_sys_no_such_symbol") }.is_none());
    static IMAGE_MARKER: u8 = 1;
    let here = some(address_info(core::ptr::from_ref(&IMAGE_MARKER).cast()));
    assert!(!here.dli_fbase.is_null());
}

#[cfg(target_os = "linux")]
#[test]
fn the_affinity_is_libcs() {
    let ours = ok(affinity());
    assert!(ours.count() > 0);
    // SAFETY: zero initializes an empty bitset. The call receives exclusive storage of
    // the stated size and must succeed before we read it.
    let theirs = unsafe {
        let mut theirs: libc::cpu_set_t = core::mem::zeroed();
        assert_eq!(libc::sched_getaffinity(0, size_of::<libc::cpu_set_t>(), &raw mut theirs), 0);
        theirs
    };
    for cpu in 0..CPU_SETSIZE {
        // SAFETY: `theirs` is an initialized `cpu_set_t` and `cpu < CPU_SETSIZE`.
        let libc_has = unsafe { libc::CPU_ISSET(cpu, &theirs) };
        assert_eq!(ours.contains(cpu), libc_has, "cpu {cpu}");
    }
    // SAFETY: `theirs` is an initialized `cpu_set_t`.
    assert_eq!(ours.count(), ok(u32::try_from(unsafe { libc::CPU_COUNT(&theirs) })));
    // Setting the set it has changes nothing.
    ok(set_affinity(&ours));
    assert_eq!(ok(affinity()), ours);
    let mut set = cpu_set_t::EMPTY;
    assert!(set.insert(3));
    assert!(!set.insert(CPU_SETSIZE));
    assert_eq!(set.count(), 1);
    assert!(set.contains(3) && !set.contains(2));
}

#[cfg(target_os = "macos")]
#[test]
fn the_task_answers_are_the_kernels() {
    // SAFETY: libc's reads the same `mach_task_self_`, set before `main`.
    assert_eq!(mach_task_self(), unsafe { libc::mach_task_self() });
    let task = ok(proc_task_info(getpid()));
    assert!(task.pti_resident_size > 0);
    #[cfg(target_arch = "aarch64")]
    {
        let basic = ok(task_basic_info_self());
        assert!({ basic.resident_size } > 0);
        // SAFETY: pthread_self identifies the live caller. Its Mach port is borrowed.
        let me = unsafe { pthread_mach_thread_np(pthread_self()) };
        let thread = ok(thread_basic_info_of(me));
        assert_eq!(thread.suspend_count, 0);
    }
    let mut buf = [0u8; 1024];
    assert!(ok(sysctl_bytes(c"kern.ostype", &mut buf)).is_some_and(|len| len > 1));
    assert_eq!(ok(sysctl_bytes(c"blaze.no.such.name", &mut buf)), None);
}
