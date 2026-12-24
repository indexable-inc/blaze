# Sources for the Unix ABI tests

The 907 distinct names used in code by the old sys tests fall into three groups.
The documentation beside the production declarations maps additional names
that occur only in porting notes. Search for `replaces libc::NAME`.

- The [150 Linux syscall numbers](src/linux/header_nr.bl) use the `SYS_`
  spelling of `sys/syscall.h`. Replace that prefix with `__NR_` in each
  target's `asm/unistd_64.h` to check [the dispatch table](src/linux/nr.bl).
  Seven legacy calls exist only on x86-64.
- The [69 error names](src/header_errno.bl) come from Darwin `sys/errno.h`
  and Linux `asm-generic/errno-base.h`, `asm-generic/errno.h` and glibc
  `bits/errno.h`. Linux aliases ENOTSUP to EOPNOTSUPP. Darwin distinguishes them.
- The table below groups the remaining names by header or existing provider.
  It lists both platforms together. An entry need only exist on the target
  that uses it. C tag names omit the leading `struct` or `union`.

The production declarations and their layout assertions travel with the
source. Tests use LP64 reference values and direct system calls through
the platform C library. This keeps cross builds independent of host headers.
On an arm64 Mac, run `clang -Werror -fsyntax-only packages/sys/darwin.c`
from the repository root and `blaze test packages/sys`. The [SDK test](darwin.c)
checks the same sizes, alignments and field offsets against the active Darwin
headers. Keep the two sets of expectations together when changing a layout.
Neither an SDK nor a network fetch is implicit in a sys build.

| Header or provider | Names |
|---|---|
| asm/hwcap.h | `HWCAP_AES HWCAP_ASIMD HWCAP_ATOMICS HWCAP_CRC32 HWCAP_PMULL HWCAP_SHA1 HWCAP_SHA2 HWCAP_SHA3 HWCAP_SHA512 HWCAP_SVE` |
| core::ffi | `c_char c_int c_long c_short c_uint c_ulong c_void` |
| dirent.h | `DT_DIR DT_UNKNOWN` |
| dlfcn.h | `Dl_info RTLD_DEFAULT RTLD_GLOBAL RTLD_LAZY RTLD_LOCAL RTLD_NOLOAD RTLD_NOW dlclose dlerror dlopen dlsym` |
| elf.h | `Elf64_Phdr PF_R PF_X PT_LOAD` |
| errno.h | `__errno_location __error` |
| fcntl.h | `AT_EMPTY_PATH AT_FDCWD AT_REMOVEDIR AT_SYMLINK_FOLLOW AT_SYMLINK_NOFOLLOW FD_CLOEXEC F_ADD_SEALS F_ALLOCATEALL F_ALLOCATECONTIG F_ALLOCATEPERSIST F_BARRIERFSYNC F_DUPFD F_DUPFD_CLOEXEC F_FULLFSYNC F_GETFD F_GETFL F_GETPATH F_GLOBAL_NOCACHE F_NOCACHE F_PEOFPOSMODE F_PREALLOCATE F_PUNCHHOLE F_RDADVISE F_RDAHEAD F_SEAL_GROW F_SEAL_SEAL F_SEAL_SHRINK F_SEAL_WRITE F_SETFD F_SETFL F_VOLPOSMODE MAX_HANDLE_SZ O_ACCMODE O_APPEND O_CLOEXEC O_CREAT O_DIRECT O_DIRECTORY O_DSYNC O_EVTONLY O_EXCL O_EXLOCK O_NOATIME O_NOCTTY O_NOFOLLOW O_NONBLOCK O_PATH O_RDONLY O_RDWR O_SHLOCK O_SYMLINK O_TRUNC O_WRONLY POSIX_FADV_DONTNEED POSIX_FADV_NOREUSE POSIX_FADV_NORMAL POSIX_FADV_RANDOM POSIX_FADV_SEQUENTIAL POSIX_FADV_WILLNEED SYNC_FILE_RANGE_WAIT_AFTER SYNC_FILE_RANGE_WAIT_BEFORE SYNC_FILE_RANGE_WRITE fcntl file_handle fstore_t openat radvisory` |
| limits.h | `PATH_MAX` |
| link.h | `dl_phdr_info` |
| linux/auxvec.h, asm/auxvec.h | `AT_CLKTCK AT_HWCAP AT_HWCAP2 AT_NULL AT_PAGESZ AT_PHDR AT_PHNUM AT_RANDOM AT_SYSINFO_EHDR` |
| linux/falloc.h | `FALLOC_FL_KEEP_SIZE FALLOC_FL_PUNCH_HOLE` |
| linux/filter.h | `BPF_ABS BPF_JEQ BPF_JMP BPF_K BPF_LD BPF_RET BPF_W sock_filter` |
| linux/fs.h | `RENAME_EXCHANGE RENAME_NOREPLACE file_clone_range` |
| linux/futex.h | `FUTEX_WAIT FUTEX_WAIT_BITSET FUTEX_WAKE` |
| linux/memfd.h | `MFD_ALLOW_SEALING MFD_CLOEXEC` |
| linux/mempolicy.h | `MPOL_BIND MPOL_DEFAULT MPOL_INTERLEAVE MPOL_LOCAL MPOL_PREFERRED` |
| linux/openat2.h | `RESOLVE_BENEATH RESOLVE_IN_ROOT RESOLVE_NO_MAGICLINKS RESOLVE_NO_SYMLINKS RESOLVE_NO_XDEV open_how` |
| linux/seccomp.h | `SECCOMP_RET_ALLOW SECCOMP_RET_ERRNO` |
| mach/arm/_structs.h, arm/_mcontext.h | `__darwin_arm_exception_state64 __darwin_arm_neon_state64 __darwin_arm_thread_state64 __darwin_mcontext64` |
| mach/kern_return.h | `KERN_SUCCESS` |
| mach/mach.h | `mach_port_t mach_task_self` |
| mach/message.h | `mach_msg_type_number_t` |
| mach/task_info.h | `MACH_TASK_BASIC_INFO MACH_TASK_BASIC_INFO_COUNT mach_task_basic_info` |
| mach/thread_info.h | `THREAD_BASIC_INFO THREAD_BASIC_INFO_COUNT TH_STATE_RUNNING thread_basic_info thread_flavor_t` |
| mach/time_value.h | `time_value_t` |
| mach/vm_statistics.h | `VM_FLAGS_SUPERPAGE_SIZE_2MB` |
| netinet/in.h | `IPPROTO_IP IPPROTO_IPV6 IPPROTO_TCP IPV6_DONTFRAG IPV6_MTU_DISCOVER IPV6_PKTINFO IPV6_PMTUDISC_PROBE IPV6_RECVPKTINFO IPV6_RECVTCLASS IPV6_TCLASS IPV6_V6ONLY IP_ADD_MEMBERSHIP IP_DONTFRAG IP_MTU_DISCOVER IP_MULTICAST_LOOP IP_MULTICAST_TTL IP_PKTINFO IP_PMTUDISC_DO IP_PMTUDISC_DONT IP_PMTUDISC_INTERFACE IP_PMTUDISC_OMIT IP_PMTUDISC_PROBE IP_PMTUDISC_WANT IP_RECVDSTADDR IP_RECVTOS IP_TOS in6_addr in6_pktinfo in_addr in_pktinfo ip_mreq sockaddr_in sockaddr_in6` |
| netinet/tcp.h | `TCP_CONGESTION TCP_FASTOPEN TCP_FASTOPEN_CONNECT TCP_KEEPALIVE TCP_KEEPCNT TCP_KEEPIDLE TCP_KEEPINTVL TCP_NODELAY TCP_NOTSENT_LOWAT TCP_QUICKACK` |
| netinet/udp.h | `SOL_UDP UDP_GRO UDP_SEGMENT` |
| poll.h | `POLLERR POLLHUP POLLIN POLLNVAL POLLOUT POLLPRI nfds_t poll pollfd` |
| pthread.h | `PTHREAD_COND_INITIALIZER PTHREAD_MUTEX_INITIALIZER pthread_attr_destroy pthread_attr_getstack pthread_attr_t pthread_cond_t pthread_getattr_np pthread_getcpuclockid pthread_getspecific pthread_key_delete pthread_key_t pthread_mutex_t pthread_self pthread_setspecific pthread_sigmask pthread_t pthread_threadid_np` |
| pwd.h | `passwd` |
| sched.h | `CLONE_NEWNET CLONE_NEWUSER CLONE_PIDFD CLONE_VFORK CLONE_VM CPU_COUNT CPU_ISSET CPU_SETSIZE cpu_set_t sched_getaffinity` |
| signal.h | `SA_NOCLDSTOP SA_NODEFER SA_ONSTACK SA_RESETHAND SA_RESTART SA_SIGINFO SIGABRT SIGALRM SIGBUS SIGCHLD SIGCONT SIGEV_THREAD_ID SIGFPE SIGHUP SIGILL SIGINFO SIGINT SIGKILL SIGPIPE SIGPROF SIGQUIT SIGRTMIN SIGSEGV SIGSTKSZ SIGSTOP SIGSYS SIGTERM SIGTRAP SIGUSR1 SIGUSR2 SIGWINCH SIGXCPU SIG_BLOCK SIG_DFL SIG_ERR SIG_IGN SIG_SETMASK SIG_UNBLOCK SS_DISABLE kill raise sigaction sigaddset sigaltstack sigevent sigfillset sighandler_t siginfo_t sigismember signal sigset_t sigval stack_t` |
| spawn.h | `POSIX_SPAWN_SETSIGDEF POSIX_SPAWN_SETSIGMASK posix_spawn_file_actions_t posix_spawnattr_t` |
| stdint.h | `uintptr_t` |
| stdio.h | `RENAME_EXCL RENAME_SWAP` |
| stdlib.h | `exit getenv getloadavg realpath unsetenv` |
| sys/attr.h | `ATTR_BIT_MAP_COUNT ATTR_CMN_ACCESSMASK ATTR_CMN_ACCTIME ATTR_CMN_CHGTIME ATTR_CMN_DEVID ATTR_CMN_FILEID ATTR_CMN_MODTIME ATTR_CMN_NAME ATTR_CMN_OBJTYPE ATTR_CMN_RETURNED_ATTRS ATTR_DIR_ALLOCSIZE ATTR_DIR_DATALENGTH ATTR_DIR_MOUNTSTATUS ATTR_FILE_ALLOCSIZE ATTR_FILE_DATALENGTH ATTR_FILE_LINKCOUNT attrlist` |
| sys/auxv.h | `getauxval` |
| sys/event.h | `EVFILT_PROC EVFILT_READ EVFILT_TIMER EVFILT_USER EVFILT_VNODE EVFILT_WRITE EV_ADD EV_CLEAR EV_DELETE EV_DISABLE EV_DISPATCH EV_ENABLE EV_EOF EV_ERROR EV_ONESHOT EV_RECEIPT NOTE_ATTRIB NOTE_DELETE NOTE_EXIT NOTE_EXITSTATUS NOTE_EXTEND NOTE_LINK NOTE_RENAME NOTE_REVOKE NOTE_TRIGGER NOTE_WRITE kevent` |
| sys/eventfd.h | `EFD_CLOEXEC EFD_NONBLOCK EFD_SEMAPHORE` |
| sys/fanotify.h, linux/fanotify.h | `FANOTIFY_METADATA_VERSION FAN_ACCESS FAN_ATTRIB FAN_CLASS_CONTENT FAN_CLASS_NOTIF FAN_CLASS_PRE_CONTENT FAN_CLOEXEC FAN_CLOSE_NOWRITE FAN_CLOSE_WRITE FAN_CREATE FAN_DELETE FAN_DELETE_SELF FAN_EVENT_ON_CHILD FAN_FS_ERROR FAN_MARK_ADD FAN_MARK_DONT_FOLLOW FAN_MARK_FILESYSTEM FAN_MARK_FLUSH FAN_MARK_IGNORED_MASK FAN_MARK_IGNORED_SURV_MODIFY FAN_MARK_MOUNT FAN_MARK_ONLYDIR FAN_MARK_REMOVE FAN_MODIFY FAN_MOVED_FROM FAN_MOVED_TO FAN_MOVE_SELF FAN_NONBLOCK FAN_ONDIR FAN_OPEN FAN_OPEN_EXEC FAN_Q_OVERFLOW FAN_RENAME FAN_REPORT_DIR_FID FAN_REPORT_FID FAN_REPORT_NAME FAN_REPORT_TARGET_FID FAN_REPORT_TID FAN_UNLIMITED_MARKS FAN_UNLIMITED_QUEUE fanotify_event_metadata fanotify_init` |
| sys/file.h | `LOCK_EX LOCK_NB LOCK_SH LOCK_UN flock` |
| sys/inotify.h | `IN_ACCESS IN_ATTRIB IN_CLOEXEC IN_CLOSE_NOWRITE IN_CLOSE_WRITE IN_CREATE IN_DELETE IN_DELETE_SELF IN_DONT_FOLLOW IN_EXCL_UNLINK IN_IGNORED IN_ISDIR IN_MASK_ADD IN_MASK_CREATE IN_MODIFY IN_MOVED_FROM IN_MOVED_TO IN_MOVE_SELF IN_NONBLOCK IN_ONESHOT IN_ONLYDIR IN_OPEN IN_Q_OVERFLOW IN_UNMOUNT inotify_event` |
| sys/ioctl.h | `FIOCLEX FIONBIO TIOCGETA TIOCPTYGNAME TIOCPTYGRANT TIOCPTYUNLK TIOCSETA TIOCSWINSZ` |
| sys/mman.h | `MADV_COLLAPSE MADV_DONTNEED MADV_FREE MADV_FREE_REUSABLE MADV_FREE_REUSE MADV_POPULATE_WRITE MADV_RANDOM MADV_SEQUENTIAL MADV_WILLNEED MAP_ANON MAP_ANONYMOUS MAP_FAILED MAP_FIXED MAP_FIXED_NOREPLACE MAP_JIT MAP_NOCACHE MAP_NORESERVE MAP_POPULATE MAP_PRIVATE MAP_SHARED MAP_STACK MS_ASYNC MS_INVALIDATE MS_SYNC PROT_EXEC PROT_NONE PROT_READ PROT_WRITE mmap mprotect msync munmap` |
| sys/mount.h | `MNT_DETACH MNT_EXPIRE MNT_FORCE MNT_IGNORE_OWNERSHIP MNT_LOCAL MS_BIND MS_NODEV MS_NOEXEC MS_NOSUID MS_PRIVATE MS_RDONLY MS_REC MS_REMOUNT UMOUNT_NOFOLLOW` |
| sys/prctl.h | `PR_GET_NAME prctl` |
| sys/proc_info.h | `PROC_PIDLISTFDS PROC_PIDTASKINFO PROX_FDTYPE_SOCKET PROX_FDTYPE_VNODE proc_bsdinfo proc_fdinfo proc_taskinfo proc_vnodepathinfo vinfo_stat vnode_info vnode_info_path` |
| sys/qos.h | `qos_class_t` |
| sys/random.h | `GRND_NONBLOCK` |
| sys/resource.h | `PRIO_PROCESS RLIMIT_AS RLIMIT_CORE RLIMIT_CPU RLIMIT_DATA RLIMIT_FSIZE RLIMIT_MEMLOCK RLIMIT_NOFILE RLIMIT_NPROC RLIMIT_STACK RLIM_INFINITY RUSAGE_INFO_V4 RUSAGE_SELF RUSAGE_THREAD getpriority getrlimit getrusage rlim_t rlimit rusage rusage_info_v4` |
| sys/socket.h | `AF_INET AF_INET6 AF_UNIX CMSG_DATA CMSG_FIRSTHDR CMSG_LEN CMSG_NXTHDR CMSG_SPACE MSG_CMSG_CLOEXEC MSG_CTRUNC MSG_DONTWAIT MSG_NOSIGNAL MSG_PEEK MSG_TRUNC MSG_WAITALL SCM_RIGHTS SHUT_RDWR SOCK_CLOEXEC SOCK_DGRAM SOCK_NONBLOCK SOCK_STREAM SOL_SOCKET SOMAXCONN SO_ACCEPTCONN SO_BROADCAST SO_ERROR SO_KEEPALIVE SO_LINGER SO_LINGER_SEC SO_NOSIGPIPE SO_PEERCRED SO_RCVBUF SO_RCVTIMEO SO_REUSEADDR SO_REUSEPORT SO_SNDBUF SO_SNDTIMEO SO_TYPE cmsghdr getsockname getsockopt linger listen mmsghdr msghdr sa_family_t sockaddr sockaddr_storage socket socketpair socklen_t ucred` |
| sys/stat.h | `STATX_BASIC_STATS STATX_BTIME STATX_CTIME STATX_INO STATX_MTIME STATX_SIZE S_IFBLK S_IFCHR S_IFDIR S_IFIFO S_IFLNK S_IFMT S_IFREG S_IFSOCK fstat stat statx` |
| sys/statfs.h, sys/mount.h | `fstatfs statfs` |
| sys/sysctl.h | `sysctlbyname` |
| sys/sysinfo.h | `sysinfo` |
| sys/sysmacros.h, sys/types.h | `major makedev minor` |
| sys/time.h | `timeval` |
| sys/types.h | `dev_t gid_t id_t mode_t off_t pid_t size_t ssize_t suseconds_t uid_t` |
| sys/ucontext.h | `REG_EFL REG_R10 REG_R11 REG_R12 REG_R13 REG_R14 REG_R15 REG_R8 REG_R9 REG_RAX REG_RBP REG_RBX REG_RCX REG_RDI REG_RDX REG_RIP REG_RSI REG_RSP mcontext_t ucontext_t` |
| sys/uio.h | `iovec preadv` |
| sys/un.h | `LOCAL_PEERPID LOCAL_PEERTOKEN SOL_LOCAL sockaddr_un` |
| sys/utsname.h | `uname utsname` |
| sys/wait.h | `P_PID WEXITED WEXITSTATUS WIFEXITED WIFSIGNALED WNOHANG WNOWAIT WTERMSIG` |
| sys/xattr.h | `XATTR_CREATE XATTR_REPLACE` |
| termios.h | `termios` |
| time.h | `CLOCK_BOOTTIME CLOCK_MONOTONIC CLOCK_MONOTONIC_COARSE CLOCK_MONOTONIC_RAW CLOCK_MONOTONIC_RAW_APPROX CLOCK_PROCESS_CPUTIME_ID CLOCK_REALTIME CLOCK_THREAD_CPUTIME_ID CLOCK_UPTIME_RAW CLOCK_UPTIME_RAW_APPROX clock_getcpuclockid clock_gettime clockid_t time time_t timespec tm` |
| unistd.h | `SEEK_DATA SEEK_HOLE STDOUT_FILENO _CS_DARWIN_USER_TEMP_DIR _SC_CLK_TCK _SC_GETPW_R_SIZE_MAX _SC_NPROCESSORS_ONLN _SC_PAGESIZE _exit close dup dup2 fsync getegid geteuid getpgid getpgrp getpid getppid getsid gettid getuid lseek pipe pread setsid syscall sysconf write` |
