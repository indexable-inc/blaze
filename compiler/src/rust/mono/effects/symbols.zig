//! What functions that no Rust source defines do to the world outside the program. A name that is missing here can do
//! anything.
const std = @import("std");
const S = []const u8;

/// `abort` ends the program at once, as running out of memory does. `process` is what others can see of it, such as its
/// number.
pub const Effect = enum(u4) { panics, allocates, blocks, files, network, clock, environment, process, random, abort };
pub const Set = std.EnumSet(Effect);
pub const capabilities = [_]Effect{ .files, .network, .clock, .environment, .process, .random };
/// What it can do, and what nobody can tell from its name.
pub const Known = struct { yes: Set = .empty, perhaps: Set = .empty };

/// Null: nobody knows.
pub fn of(symbol: S) ?Known {
    // `fn$VARIANT`, as Apple's libraries have it, is `fn`.
    // A remaining leading `\x01` is a non-C literal symbol (e.g. un-underscored on Mach-O).
    const name = symbol[0 .. std.mem.findScalar(u8, symbol, '$') orelse symbol.len];
    if (name.len != 0 and name[0] == 1) return null;
    inline for (rows) |row| {
        const set = comptime Known{ .yes = .initMany(row[0]), .perhaps = .initMany(row[1]) };
        const known = comptime std.StaticStringMap(void).initComptime(pairs(row[2]));
        if (known.has(name)) return set;
    }
    return null;
}

const Row = struct { []const Effect, []const Effect, S };
const rows = [_]Row{
    .{
        &.{},
        &.{},
        "memcpy memmove memset memcmp memchr memrchr bcmp strlen strnlen strcmp strncmp strchr strerror_r __error __errno_location free __rust_dealloc __rust_no_alloc_shim_is_unstable_v2 pthread_self pthread_equal pthread_getspecific pthread_setspecific pthread_key_delete pthread_attr_init pthread_attr_destroy pthread_attr_setstacksize pthread_attr_getstack pthread_get_stackaddr_np pthread_get_stacksize_np pthread_mutex_init pthread_mutex_unlock pthread_mutex_trylock pthread_mutex_destroy pthread_mutexattr_init pthread_mutexattr_settype pthread_mutexattr_destroy pthread_cond_init pthread_cond_signal pthread_cond_broadcast pthread_cond_destroy pthread_condattr_init pthread_condattr_destroy pthread_condattr_setclock pthread_rwlock_unlock sched_yield os_unfair_lock_unlock os_unfair_lock_trylock __ulock_wake dispatch_semaphore_signal htons htonl ntohs ntohl sin sinf cos cosf tan tanf asin asinf acos acosf atan atanf atan2 atan2f sinh sinhf cosh coshf tanh tanhf asinh acosh atanh exp expf exp2 exp2f expm1 expm1f log logf log2 log2f log10 log10f log1p log1pf pow powf sqrt sqrtf cbrt cbrtf hypot hypotf fma fmaf fmod fmodf floor floorf ceil ceilf round roundf rint rintf trunc truncf fdim fdimf fmin fminf fmax fmaxf ldexp ldexpf tgamma tgammaf lgamma_r lgammaf_r erf erff erfc erfcf",
    },
    .{
        &.{.allocates},
        &.{},
        "malloc calloc realloc reallocf aligned_alloc posix_memalign malloc_zone_malloc pthread_key_create strdup",
    },
    .{ &.{.panics}, &.{}, "__rust_start_panic _Unwind_RaiseException _Unwind_Resume _Unwind_Resume_or_Rethrow" },
    .{
        &.{.blocks},
        &.{},
        "pthread_mutex_lock pthread_join pthread_cond_wait pthread_cond_timedwait pthread_rwlock_rdlock pthread_rwlock_wrlock os_unfair_lock_lock __ulock_wait __ulock_wait2 dispatch_semaphore_wait sleep usleep nanosleep clock_nanosleep",
    },
    // They run a function that they are given, now or later.
    .{ &.{.process}, std.enums.values(Effect), "pthread_create atexit signal sigaction" },
    // Memory without a file, or a file.
    .{ &.{}, &.{.files}, "mmap munmap" },
    // The number of an open file does not say what it is: a file, a pipe or a connection.
    .{
        &.{.blocks},
        &.{ .files, .network },
        "read readv write writev poll select kevent epoll_wait close ioctl fcntl dup dup2",
    },
    .{
        &.{ .files, .blocks },
        &.{},
        "open openat creat pread preadv pwrite pwritev lseek lseek64 fsync fdatasync ftruncate ftruncate64 truncate stat stat64 fstat fstat64 lstat lstat64 fstatat fstatat64 statx access faccessat mkdir mkdirat rmdir unlink unlinkat rename renameat link linkat symlink symlinkat readlink readlinkat realpath chmod fchmod chown fchown lchown utimes futimes utimensat futimens opendir fdopendir readdir readdir_r readdir64 readdir64_r closedir dirfd flock copyfile fcopyfile clonefile clonefileat fclonefileat sendfile copy_file_range isatty umask mkfifo mkstemp msync",
    },
    .{
        &.{ .network, .blocks },
        &.{},
        "socket socketpair connect bind listen accept accept4 send sendto sendmsg recv recvfrom recvmsg shutdown getsockopt setsockopt getsockname getpeername getaddrinfo freeaddrinfo gai_strerror gethostname res_init",
    },
    .{
        &.{.clock},
        &.{},
        "clock_gettime clock_getres clock_gettime_nsec_np gettimeofday time mach_absolute_time mach_continuous_time mach_timebase_info localtime_r gmtime_r",
    },
    .{
        &.{.environment},
        &.{},
        "getenv setenv unsetenv putenv environ _NSGetEnviron _NSGetArgc _NSGetArgv getcwd chdir sysconf sysctl sysctlbyname getauxval confstr getpwuid_r uname",
    },
    .{ &.{ .process, .blocks }, &.{}, "waitpid wait wait4 waitid system posix_spawn posix_spawnp fork vfork" },
    .{ &.{.abort}, &.{}, "__rust_alloc_error_handler abort" },
    .{
        &.{.process},
        &.{},
        "exit _exit execv execve execvp getpid _getpid getppid getuid geteuid getgid getegid setuid setgid setsid setpgid setgroups kill killpg raise sigaltstack sigemptyset sigaddset pthread_sigmask pthread_kill pipe pipe2 pthread_detach pthread_setname_np pthread_threadid_np posix_spawnattr_init posix_spawnattr_destroy posix_spawnattr_setflags posix_spawnattr_setpgroup posix_spawnattr_setsigdefault posix_spawnattr_setsigmask posix_spawn_file_actions_init posix_spawn_file_actions_destroy posix_spawn_file_actions_adddup2 sched_getaffinity",
    },
    .{
        &.{.random},
        &.{},
        "getentropy getrandom arc4random arc4random_buf arc4random_uniform CCRandomGenerateBytes SecRandomCopyBytes rand srand random",
    },
};

fn pairs(comptime words: S) []const struct { S } {
    @setEvalBranchQuota(100_000);
    var out: []const struct { S } = &.{};
    var it = std.mem.tokenizeScalar(u8, words, ' ');
    while (it.next()) |x| out = out ++ .{.{x}};
    return out;
}

test "rust.world symbols: a name that is not listed is unknown, and one is never listed twice" {
    const t = std.testing;
    try t.expectEqual(null, of("frobnicate"));
    try t.expect(of("memcpy").?.yes.eql(.empty));
    try t.expect(of("open$NOCANCEL").?.yes.contains(.files));
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    defer seen.deinit(t.allocator);
    for (rows) |row| {
        var it = std.mem.tokenizeScalar(u8, row[2], ' ');
        while (it.next()) |x| try t.expect(!(try seen.getOrPut(t.allocator, x)).found_existing);
    }
}
