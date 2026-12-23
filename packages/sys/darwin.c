// Darwin arm64 LP64. Check the sys layout expectations against the active SDK.
// clang -fsyntax-only packages/sys/darwin.c
#define __APPLE_USE_RFC_3542
#include <dlfcn.h>
#include <fcntl.h>
#include <mach/mach.h>
#include <mach/mach_time.h>
#include <netinet/in.h>
#include <poll.h>
#include <pthread.h>
#include <pwd.h>
#include <signal.h>
#include <spawn.h>
#include <stddef.h>
#include <sys/attr.h>
#include <sys/event.h>
#include <sys/mount.h>
#include <sys/proc_info.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/sysctl.h>
#include <sys/ucontext.h>
#include <sys/uio.h>
#include <sys/un.h>
#include <sys/utsname.h>
#include <termios.h>
#include <time.h>

#define SIZE(T, n) _Static_assert(sizeof(T) == n, #T " size")
#define CHECK_ALIGN(T, n) _Static_assert(_Alignof(T) == n, #T " alignment")
#define OFFSET(T, f, n) _Static_assert(offsetof(T, f) == n, #T "." #f)

SIZE(posix_spawnattr_t, 8);
SIZE(posix_spawn_file_actions_t, 8);
SIZE(const char *, 8);

SIZE(struct pollfd, 8);
CHECK_ALIGN(struct pollfd, 4);

SIZE(struct timespec, 16);
CHECK_ALIGN(struct timespec, 8);
OFFSET(struct timespec, tv_sec, 0);
OFFSET(struct timespec, tv_nsec, 8);

SIZE(struct timeval, 16);
CHECK_ALIGN(struct timeval, 8);
OFFSET(struct timeval, tv_sec, 0);
OFFSET(struct timeval, tv_usec, 8);

SIZE(struct tm, 56);
CHECK_ALIGN(struct tm, 8);
OFFSET(struct tm, tm_sec, 0);
OFFSET(struct tm, tm_mday, 12);
OFFSET(struct tm, tm_year, 20);
OFFSET(struct tm, tm_isdst, 32);
OFFSET(struct tm, tm_gmtoff, 40);
OFFSET(struct tm, tm_zone, 48);

SIZE(struct kevent, 32);
CHECK_ALIGN(struct kevent, 4);
OFFSET(struct kevent, ident, 0);
OFFSET(struct kevent, filter, 8);
OFFSET(struct kevent, flags, 10);
OFFSET(struct kevent, fflags, 12);
OFFSET(struct kevent, data, 16);
OFFSET(struct kevent, udata, 24);

SIZE(time_value_t, 8);
CHECK_ALIGN(time_value_t, 4);
OFFSET(time_value_t, seconds, 0);
OFFSET(time_value_t, microseconds, 4);

SIZE(struct radvisory, 16);
CHECK_ALIGN(struct radvisory, 8);
OFFSET(struct radvisory, ra_offset, 0);
OFFSET(struct radvisory, ra_count, 8);

SIZE(fstore_t, 32);
CHECK_ALIGN(fstore_t, 8);
OFFSET(fstore_t, fst_flags, 0);
OFFSET(fstore_t, fst_posmode, 4);
OFFSET(fstore_t, fst_offset, 8);
OFFSET(fstore_t, fst_length, 16);
OFFSET(fstore_t, fst_bytesalloc, 24);

OFFSET(struct stat, st_birthtime, 80);
OFFSET(struct stat, st_flags, 116);
OFFSET(struct stat, st_gen, 120);
SIZE(struct stat, 144);
CHECK_ALIGN(struct stat, 8);
OFFSET(struct stat, st_dev, 0);
OFFSET(struct stat, st_ino, 8);
OFFSET(struct stat, st_nlink, 6);
OFFSET(struct stat, st_mode, 4);
OFFSET(struct stat, st_uid, 16);
OFFSET(struct stat, st_gid, 20);
OFFSET(struct stat, st_rdev, 24);
OFFSET(struct stat, st_size, 96);
OFFSET(struct stat, st_blksize, 112);
OFFSET(struct stat, st_blocks, 104);
OFFSET(struct stat, st_atimespec, 32);
OFFSET(struct stat, st_atimespec.tv_nsec, 40);
OFFSET(struct stat, st_mtimespec, 48);
OFFSET(struct stat, st_mtimespec.tv_nsec, 56);
OFFSET(struct stat, st_ctimespec, 64);
OFFSET(struct stat, st_ctimespec.tv_nsec, 72);

SIZE(struct statfs, 2168);
CHECK_ALIGN(struct statfs, 8);
OFFSET(struct statfs, f_bsize, 0);
OFFSET(struct statfs, f_iosize, 4);
OFFSET(struct statfs, f_blocks, 8);
OFFSET(struct statfs, f_bfree, 16);
OFFSET(struct statfs, f_bavail, 24);
OFFSET(struct statfs, f_files, 32);
OFFSET(struct statfs, f_ffree, 40);
OFFSET(struct statfs, f_fsid, 48);
OFFSET(struct statfs, f_owner, 56);
OFFSET(struct statfs, f_type, 60);
OFFSET(struct statfs, f_flags, 64);
OFFSET(struct statfs, f_fssubtype, 68);
OFFSET(struct statfs, f_fstypename, 72);
OFFSET(struct statfs, f_mntonname, 88);
OFFSET(struct statfs, f_mntfromname, 1112);
OFFSET(struct statfs, f_flags_ext, 2136);

SIZE(struct attrlist, 24);
CHECK_ALIGN(struct attrlist, 4);
OFFSET(struct attrlist, bitmapcount, 0);
OFFSET(struct attrlist, reserved, 2);
OFFSET(struct attrlist, commonattr, 4);
OFFSET(struct attrlist, volattr, 8);
OFFSET(struct attrlist, dirattr, 12);
OFFSET(struct attrlist, fileattr, 16);
OFFSET(struct attrlist, forkattr, 20);

SIZE(struct utsname, 1280);
CHECK_ALIGN(struct utsname, 1);
OFFSET(struct utsname, sysname, 0);
OFFSET(struct utsname, nodename, 256);
OFFSET(struct utsname, release, 512);
OFFSET(struct utsname, version, 768);
OFFSET(struct utsname, machine, 1024);

SIZE(rlim_t, 8);
CHECK_ALIGN(rlim_t, 8);

SIZE(struct rlimit, 16);
CHECK_ALIGN(struct rlimit, 8);
OFFSET(struct rlimit, rlim_cur, 0);
OFFSET(struct rlimit, rlim_max, 8);

SIZE(struct rusage, 144);
CHECK_ALIGN(struct rusage, 8);
OFFSET(struct rusage, ru_minflt, 64);

SIZE(pthread_t, 8);
CHECK_ALIGN(pthread_t, 8);

SIZE(pthread_key_t, 8);
CHECK_ALIGN(pthread_key_t, 8);

SIZE(pthread_attr_t, 64);
CHECK_ALIGN(pthread_attr_t, 8);

SIZE(pthread_mutex_t, 64);
CHECK_ALIGN(pthread_mutex_t, 8);

SIZE(pthread_cond_t, 48);
CHECK_ALIGN(pthread_cond_t, 8);

SIZE(Dl_info, 32);
CHECK_ALIGN(Dl_info, 8);
OFFSET(Dl_info, dli_fname, 0);
OFFSET(Dl_info, dli_fbase, 8);
OFFSET(Dl_info, dli_sname, 16);
OFFSET(Dl_info, dli_saddr, 24);

SIZE(struct passwd, 72);
CHECK_ALIGN(struct passwd, 8);
OFFSET(struct passwd, pw_name, 0);
OFFSET(struct passwd, pw_passwd, 8);
OFFSET(struct passwd, pw_uid, 16);
OFFSET(struct passwd, pw_gid, 20);
OFFSET(struct passwd, pw_gecos, 40);
OFFSET(struct passwd, pw_dir, 48);
OFFSET(struct passwd, pw_shell, 56);
OFFSET(struct passwd, pw_change, 24);
OFFSET(struct passwd, pw_class, 32);
OFFSET(struct passwd, pw_expire, 64);

SIZE(mach_port_t, 4);
CHECK_ALIGN(mach_port_t, 4);

SIZE(thread_flavor_t, 4);
CHECK_ALIGN(thread_flavor_t, 4);

SIZE(mach_msg_type_number_t, 4);
CHECK_ALIGN(mach_msg_type_number_t, 4);

SIZE(struct thread_basic_info, 40);
CHECK_ALIGN(struct thread_basic_info, 4);
OFFSET(struct thread_basic_info, user_time, 0);
OFFSET(struct thread_basic_info, system_time, 8);
OFFSET(struct thread_basic_info, cpu_usage, 16);
OFFSET(struct thread_basic_info, policy, 20);
OFFSET(struct thread_basic_info, run_state, 24);
OFFSET(struct thread_basic_info, flags, 28);
OFFSET(struct thread_basic_info, suspend_count, 32);
OFFSET(struct thread_basic_info, sleep_time, 36);

SIZE(struct mach_task_basic_info, 48);
CHECK_ALIGN(struct mach_task_basic_info, 4);
OFFSET(struct mach_task_basic_info, virtual_size, 0);
OFFSET(struct mach_task_basic_info, resident_size, 8);
OFFSET(struct mach_task_basic_info, resident_size_max, 16);
OFFSET(struct mach_task_basic_info, user_time, 24);
OFFSET(struct mach_task_basic_info, system_time, 32);
OFFSET(struct mach_task_basic_info, policy, 40);
OFFSET(struct mach_task_basic_info, suspend_count, 44);

SIZE(struct proc_taskinfo, 96);
CHECK_ALIGN(struct proc_taskinfo, 8);
OFFSET(struct proc_taskinfo, pti_virtual_size, 0);
OFFSET(struct proc_taskinfo, pti_resident_size, 8);
OFFSET(struct proc_taskinfo, pti_total_user, 16);
OFFSET(struct proc_taskinfo, pti_total_system, 24);
OFFSET(struct proc_taskinfo, pti_threads_user, 32);
OFFSET(struct proc_taskinfo, pti_threads_system, 40);
OFFSET(struct proc_taskinfo, pti_policy, 48);
OFFSET(struct proc_taskinfo, pti_faults, 52);
OFFSET(struct proc_taskinfo, pti_threadnum, 84);
OFFSET(struct proc_taskinfo, pti_numrunning, 88);
OFFSET(struct proc_taskinfo, pti_priority, 92);

SIZE(struct proc_fdinfo, 8);
CHECK_ALIGN(struct proc_fdinfo, 4);
OFFSET(struct proc_fdinfo, proc_fd, 0);
OFFSET(struct proc_fdinfo, proc_fdtype, 4);

SIZE(struct rusage_info_v4, 296);
CHECK_ALIGN(struct rusage_info_v4, 8);
OFFSET(struct rusage_info_v4, ri_user_time, 16);
OFFSET(struct rusage_info_v4, ri_system_time, 24);
OFFSET(struct rusage_info_v4, ri_phys_footprint, 72);
OFFSET(struct rusage_info_v4, ri_diskio_bytesread, 144);
OFFSET(struct rusage_info_v4, ri_diskio_byteswritten, 152);
OFFSET(struct rusage_info_v4, ri_instructions, 248);
OFFSET(struct rusage_info_v4, ri_cycles, 256);
OFFSET(struct rusage_info_v4, ri_lifetime_max_phys_footprint, 240);
OFFSET(struct rusage_info_v4, ri_pageins, 48);

SIZE(struct vinfo_stat, 136);
CHECK_ALIGN(struct vinfo_stat, 8);
OFFSET(struct vinfo_stat, vst_dev, 0);
OFFSET(struct vinfo_stat, vst_mode, 4);
OFFSET(struct vinfo_stat, vst_nlink, 6);
OFFSET(struct vinfo_stat, vst_ino, 8);
OFFSET(struct vinfo_stat, vst_uid, 16);
OFFSET(struct vinfo_stat, vst_gid, 20);
OFFSET(struct vinfo_stat, vst_atime, 24);
OFFSET(struct vinfo_stat, vst_mtime, 40);
OFFSET(struct vinfo_stat, vst_ctime, 56);
OFFSET(struct vinfo_stat, vst_birthtime, 72);
OFFSET(struct vinfo_stat, vst_size, 88);
OFFSET(struct vinfo_stat, vst_blocks, 96);
OFFSET(struct vinfo_stat, vst_blksize, 104);
OFFSET(struct vinfo_stat, vst_flags, 108);
OFFSET(struct vinfo_stat, vst_gen, 112);
OFFSET(struct vinfo_stat, vst_rdev, 116);
OFFSET(struct vinfo_stat, vst_qspare, 120);

SIZE(struct vnode_info, 152);
CHECK_ALIGN(struct vnode_info, 8);
OFFSET(struct vnode_info, vi_stat, 0);
OFFSET(struct vnode_info, vi_type, 136);
OFFSET(struct vnode_info, vi_pad, 140);
OFFSET(struct vnode_info, vi_fsid, 144);

SIZE(struct vnode_info_path, 1176);
CHECK_ALIGN(struct vnode_info_path, 8);
OFFSET(struct vnode_info_path, vip_vi, 0);
OFFSET(struct vnode_info_path, vip_path, 152);

SIZE(struct in_addr, 4);
CHECK_ALIGN(struct in_addr, 4);

SIZE(struct in6_addr, 16);
CHECK_ALIGN(struct in6_addr, 4);

SIZE(struct sockaddr, 16);
CHECK_ALIGN(struct sockaddr, 1);

SIZE(struct sockaddr_storage, 128);
CHECK_ALIGN(struct sockaddr_storage, 8);
OFFSET(struct sockaddr_storage, ss_len, 0);
OFFSET(struct sockaddr_storage, ss_family, 1);

SIZE(struct sockaddr_in, 16);
CHECK_ALIGN(struct sockaddr_in, 4);
OFFSET(struct sockaddr_in, sin_family, 1);
OFFSET(struct sockaddr_in, sin_port, 2);
OFFSET(struct sockaddr_in, sin_addr, 4);

SIZE(struct sockaddr_in6, 28);
CHECK_ALIGN(struct sockaddr_in6, 4);
OFFSET(struct sockaddr_in6, sin6_family, 1);
OFFSET(struct sockaddr_in6, sin6_port, 2);
OFFSET(struct sockaddr_in6, sin6_flowinfo, 4);
OFFSET(struct sockaddr_in6, sin6_addr, 8);
OFFSET(struct sockaddr_in6, sin6_scope_id, 24);

SIZE(struct sockaddr_un, 106);
CHECK_ALIGN(struct sockaddr_un, 1);
OFFSET(struct sockaddr_un, sun_family, 1);
OFFSET(struct sockaddr_un, sun_path, 2);

SIZE(struct in_pktinfo, 12);
CHECK_ALIGN(struct in_pktinfo, 4);
OFFSET(struct in_pktinfo, ipi_spec_dst, 4);
OFFSET(struct in_pktinfo, ipi_addr, 8);

SIZE(struct in6_pktinfo, 20);
CHECK_ALIGN(struct in6_pktinfo, 4);
OFFSET(struct in6_pktinfo, ipi6_ifindex, 16);

SIZE(struct linger, 8);
CHECK_ALIGN(struct linger, 4);
OFFSET(struct linger, l_linger, 4);

SIZE(struct msghdr, 48);
CHECK_ALIGN(struct msghdr, 8);
OFFSET(struct msghdr, msg_namelen, 8);
OFFSET(struct msghdr, msg_iov, 16);
OFFSET(struct msghdr, msg_iovlen, 24);
OFFSET(struct msghdr, msg_control, 32);
OFFSET(struct msghdr, msg_controllen, 40);
OFFSET(struct msghdr, msg_flags, 44);

SIZE(struct cmsghdr, 12);
CHECK_ALIGN(struct cmsghdr, 4);
OFFSET(struct cmsghdr, cmsg_level, 4);
OFFSET(struct cmsghdr, cmsg_type, 8);

SIZE(sigset_t, 4);
CHECK_ALIGN(sigset_t, 4);

SIZE(struct sigaction, 16);
CHECK_ALIGN(struct sigaction, 8);
OFFSET(struct sigaction, sa_sigaction, 0);
OFFSET(struct sigaction, sa_mask, 8);
OFFSET(struct sigaction, sa_flags, 12);

SIZE(stack_t, 24);
CHECK_ALIGN(stack_t, 8);
OFFSET(stack_t, ss_sp, 0);
OFFSET(stack_t, ss_size, 8);
OFFSET(stack_t, ss_flags, 16);

SIZE(union sigval, 8);
CHECK_ALIGN(union sigval, 8);
OFFSET(union sigval, sival_ptr, 0);

SIZE(siginfo_t, 104);
CHECK_ALIGN(siginfo_t, 8);
OFFSET(siginfo_t, si_signo, 0);
OFFSET(siginfo_t, si_errno, 4);
OFFSET(siginfo_t, si_code, 8);
OFFSET(siginfo_t, si_pid, 12);
OFFSET(siginfo_t, si_uid, 16);
OFFSET(siginfo_t, si_status, 20);
OFFSET(siginfo_t, si_addr, 24);
OFFSET(siginfo_t, si_value, 32);
OFFSET(siginfo_t, si_band, 40);

SIZE(struct __darwin_arm_exception_state64, 16);
CHECK_ALIGN(struct __darwin_arm_exception_state64, 8);
OFFSET(struct __darwin_arm_exception_state64, __far, 0);
OFFSET(struct __darwin_arm_exception_state64, __esr, 8);
OFFSET(struct __darwin_arm_exception_state64, __exception, 12);

SIZE(struct __darwin_arm_thread_state64, 272);
CHECK_ALIGN(struct __darwin_arm_thread_state64, 8);
OFFSET(struct __darwin_arm_thread_state64, __x, 0);
OFFSET(struct __darwin_arm_thread_state64, __fp, 232);
OFFSET(struct __darwin_arm_thread_state64, __lr, 240);
OFFSET(struct __darwin_arm_thread_state64, __sp, 248);
OFFSET(struct __darwin_arm_thread_state64, __pc, 256);
OFFSET(struct __darwin_arm_thread_state64, __cpsr, 264);

SIZE(struct __darwin_arm_neon_state64, 528);
CHECK_ALIGN(struct __darwin_arm_neon_state64, 16);
OFFSET(struct __darwin_arm_neon_state64, __v, 0);
OFFSET(struct __darwin_arm_neon_state64, __fpsr, 512);
OFFSET(struct __darwin_arm_neon_state64, __fpcr, 516);

SIZE(struct __darwin_mcontext64, 816);
CHECK_ALIGN(struct __darwin_mcontext64, 16);
OFFSET(struct __darwin_mcontext64, __es, 0);
OFFSET(struct __darwin_mcontext64, __ss, 16);
OFFSET(struct __darwin_mcontext64, __ns, 288);

SIZE(ucontext_t, 56);
CHECK_ALIGN(ucontext_t, 8);
OFFSET(ucontext_t, uc_onstack, 0);
OFFSET(ucontext_t, uc_sigmask, 4);
OFFSET(ucontext_t, uc_stack, 8);
OFFSET(ucontext_t, uc_link, 32);
OFFSET(ucontext_t, uc_mcsize, 40);
OFFSET(ucontext_t, uc_mcontext, 48);

SIZE(mach_timebase_info_data_t, 8);
CHECK_ALIGN(mach_timebase_info_data_t, 4);
OFFSET(mach_timebase_info_data_t, numer, 0);
OFFSET(mach_timebase_info_data_t, denom, 4);

_Static_assert(HOST_VM_INFO64_REV1_COUNT * sizeof(integer_t) == 152, "VM statistics revision 1");
OFFSET(struct vm_statistics64, wire_count, 12);
OFFSET(struct vm_statistics64, purgeable_count, 88);
OFFSET(struct vm_statistics64, compressor_page_count, 128);
OFFSET(struct vm_statistics64, external_page_count, 136);
OFFSET(struct vm_statistics64, internal_page_count, 140);

SIZE(struct xsw_usage, 32);
OFFSET(struct xsw_usage, xsu_total, 0);
OFFSET(struct xsw_usage, xsu_used, 16);

SIZE(struct proc_bsdinfo, 136);
OFFSET(struct proc_bsdinfo, pbi_pid, 12);
OFFSET(struct proc_bsdinfo, pbi_ppid, 16);
OFFSET(struct proc_bsdinfo, pbi_uid, 20);
OFFSET(struct proc_bsdinfo, pbi_comm, 48);
OFFSET(struct proc_bsdinfo, pbi_name, 64);
OFFSET(struct proc_bsdinfo, pbi_start_tvsec, 120);

SIZE(struct proc_vnodepathinfo, 2352);
OFFSET(struct proc_vnodepathinfo, pvi_cdir, 0);
OFFSET(struct proc_vnodepathinfo, pvi_rdir, 1176);

CHECK_ALIGN(struct kinfo_proc, 8);
SIZE(struct kinfo_proc, 648);
OFFSET(struct kinfo_proc, kp_proc.p_starttime, 0);
OFFSET(struct kinfo_proc, kp_proc.p_pid, 40);
OFFSET(struct kinfo_proc, kp_proc.p_comm, 243);
OFFSET(struct kinfo_proc, kp_eproc.e_ppid, 560);
OFFSET(struct kinfo_proc, kp_eproc.e_tdev, 572);

SIZE(struct termios, 72);

SIZE(struct iovec, 16);
CHECK_ALIGN(struct iovec, 8);

SIZE(struct ip_mreq, 8);
CHECK_ALIGN(struct ip_mreq, 4);
