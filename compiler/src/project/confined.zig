//! Runs a built program for a person: its streams, arguments and environment are theirs.
//! It reads the system's libraries and its package, writes there and in a temporary folder of its own, starts no other
//! program or process and reaches no other process. `May` says what else it is given.
const std = @import("std");
const builtin = @import("builtin");
const linux = std.os.linux;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

/// Asked before a build whose result could not run.
pub fn supported() error{ GapConfinedRunner, GapLandlock }!void {
    switch (builtin.os.tag) {
        .macos => {},
        .linux => {
            const version = 1;
            const abi = linux.syscall3(.landlock_create_ruleset, 0, 0, version);
            // The third is the first that keeps a program from truncating files.
            if (linux.errno(abi) != .SUCCESS or abi < 3) return error.GapLandlock;
        },
        else => return error.GapConfinedRunner,
    }
}

/// What a program is given beside itself and the system's libraries. A folder may also be a file.
pub const May = struct {
    /// Null for a file alone: what lies beside it, perhaps a whole home directory, is not its own.
    package: ?S,
    /// Others' packages are only read, so that the next run finds them as they were fetched.
    keep: bool = false,
    read: []const S = &.{},
    write: []const S = &.{},
    /// Addresses of the internet and of this machine, never a socket that is a file.
    net: bool = false,
};

/// The program's status, or as in a shell 128 and the signal that ended it.
pub fn run(a: A, io: Io, may: May, file: S, args: []const S) !u8 {
    const cwd = Io.Dir.cwd();
    const real = try cwd.realPathFileAlloc(io, file, a);
    var env = try environment(a);
    const temp = try scratch(a, io, &env);
    defer cwd.deleteTree(io, temp) catch |err| std.debug.print("not removed: {s}: {t}\n", .{ temp, err });
    try env.put("TMPDIR", temp);
    var reads: std.ArrayList(S) = .empty;
    var writes: std.ArrayList(S) = .empty;
    for (may.read) |p| try reads.append(a, try cwd.realPathFileAlloc(io, p, a));
    for (may.write) |p| try writes.append(a, try cwd.realPathFileAlloc(io, p, a));
    try writes.append(a, temp);
    if (may.package) |p| try (if (may.keep) &reads else &writes).append(a, try cwd.realPathFileAlloc(io, p, a));
    const whole: May = .{ .package = null, .read = reads.items, .write = writes.items, .net = may.net };
    return switch (builtin.os.tag) {
        .macos => apple(a, io, whole, real, args, &env),
        .linux => landlock(a, io, whole, real, args, &env),
        else => error.GapConfinedRunner,
    };
}

/// This process's own.
pub fn environment(a: A) !std.process.Environ.Map {
    const own: std.process.Environ = .{ .block = if (builtin.os.tag == .windows) .global else .{ .slice = @ptrCast(std.mem.span(std.c.environ)) } };
    return own.createMap(a);
}

/// A new folder that only this user can open.
fn scratch(a: A, io: Io, env: *const std.process.Environ.Map) !S {
    const base = env.get("TMPDIR") orelse "/tmp";
    var random: [8]u8 = undefined;
    io.random(&random);
    const made = try std.fmt.allocPrint(a, "{s}/blaze-run-{s}", .{ std.mem.trimEnd(u8, base, "/"), &std.fmt.bytesToHex(random, .lower) });
    try Io.Dir.cwd().createDir(io, made, .fromMode(0o700));
    return Io.Dir.cwd().realPathFileAlloc(io, made, a);
}

fn ended(signal: u32) error{UnknownSignal}!u8 {
    return std.math.cast(u8, 128 + signal) orelse error.UnknownSignal;
}

const profile =
    \\(version 1)
    \\(deny default)
    \\(allow process-exec (literal (param "PROGRAM")))
    \\(allow file-read-metadata)
    \\(allow file-read* (literal "/") (literal (param "PROGRAM")) (subpath (param "PACKAGE"))
    \\    (subpath "/usr/lib") (subpath "/usr/share") (subpath "/System/Library") (subpath "/dev"))
    \\(allow file-write* (subpath (param "PACKAGE")) (literal "/dev/null") (literal "/dev/tty"))
    \\(allow sysctl-read)
    \\(allow signal (target self))
;

pub const Limit = enum { slow, loud };
/// `end` is how the program ended, or the limit that ended it. The text is what it said until then.
pub const Said = struct { end: union(enum) { term: std.process.Child.Term, limit: Limit }, stdout: []u8, stderr: []u8 };

/// When a program counts as one that hangs. It goes by what the program did and not by the clock, so that a Mac with much
/// other work ends no sound one. All in nanoseconds of processor time but for the ticks.
const Patience = struct {
    /// Seconds between two looks at a silent program.
    const tick = 5;
    /// So much work without a word.
    const silent = 20 * std.time.ns_per_s;
    /// So much work at all.
    const whole = 300 * std.time.ns_per_s;
    /// Less than this in a tick is no work: a thread that wakes up to look at a clock.
    const some = 5 * std.time.ns_per_ms;
    /// So many ticks in a row without work or a word.
    const still = 12;

    spoke: u64 = 0,
    last: u64 = 0,
    idle: u32 = 0,

    fn ends(p: *Patience, spent: u64, said: bool) bool {
        p.idle = if (said or spent -| p.last >= some) 0 else p.idle + 1;
        p.last = spent;
        if (said) p.spoke = spent;
        return p.idle >= still or spent -| p.spoke >= silent or spent >= whole;
    }
};

/// Of all threads of a child, in nanoseconds.
fn processorTime(pid: std.c.pid_t) ?u64 {
    const counters = @import("../fast/os_fast.zig").counters;
    var out: counters.Usage = undefined;
    if (counters.proc_pid_rusage(pid, 4, &out) != 0) return null;
    var base: std.c.mach_timebase_info_data = undefined;
    if (std.c.mach_timebase_info(&base) != 0) return null;
    // Its first two are what the program and what the system spent for it.
    return @intCast(@as(u128, out.before[0] + out.before[1]) * base.numer / base.denom);
}

test "rust.check a confined program hangs when it works or waits without a word, however slow the clock makes it" {
    const s = std.time.ns_per_s;
    const Look = struct { u64, bool };
    const Case = struct { looks: []const Look, ends: bool };
    for ([_]Case{
        // Not started yet for 55 s, then a word.
        .{ .looks = &(@as([11]Look, @splat(.{ 0, false })) ++ [_]Look{.{ s, true }}), .ends = false },
        .{ .looks = &@as([12]Look, @splat(.{ 0, false })), .ends = true },
        .{ .looks = &@as([12]Look, @splat(.{ 7 * s, false })), .ends = false },
        .{ .looks = &.{ .{ 19 * s, false }, .{ 19 * s, true }, .{ 38 * s, false } }, .ends = false },
        .{ .looks = &.{ .{ s, true }, .{ 21 * s, false } }, .ends = true },
        .{ .looks = &.{.{ 300 * s, true }}, .ends = true },
    }) |case| {
        var p: Patience = .{};
        const over = for (case.looks) |look| {
            if (p.ends(look[0], look[1])) break true;
        } else false;
        try std.testing.expectEqual(case.ends, over);
    }
    if (builtin.os.tag != .macos) return;
    var turns: u64 = 0;
    const before = processorTime(std.c.getpid()).?;
    while (processorTime(std.c.getpid()).? - before < 20 * std.time.ns_per_ms) turns += 1;
    try std.testing.expect(turns != 0);
}

/// What the program says, for a comparison. `env` is all of its environment. Both paths are canonical.
/// With `at_home` it starts in the package, as Cargo starts tests.
pub fn capture(a: A, io: Io, package: S, real: S, args: []const S, at_home: bool, env: *const std.process.Environ.Map) !Said {
    if (builtin.os.tag != .macos) return error.GapConfinedRunner;
    const most = 1 << 20;
    var child = try std.process.spawn(io, .{
        .argv = try wrapped(a, package, real, args),
        .cwd = if (at_home) .{ .path = package } else .inherit,
        .environ_map = env,
        .stdin = .ignore,
        .stdout = .pipe,
        .stderr = .pipe,
    });
    defer child.kill(io);
    var buffer: Io.File.MultiReader.Buffer(2) = undefined;
    var both: Io.File.MultiReader = undefined;
    both.init(a, io, buffer.toStreams(), &.{ child.stdout.?, child.stderr.? });
    defer both.deinit();
    const tick: Io.Timeout = .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(Patience.tick) } };
    var patience: Patience = .{};
    const limit: ?Limit = while (true) {
        const said = if (both.fill(4096, tick)) |_| true else |err| switch (err) {
            error.EndOfStream => break null,
            error.Timeout => false,
            else => |e| return e,
        };
        if (@max(both.reader(0).buffered().len, both.reader(1).buffered().len) > most) break .loud;
        // Only a program that ended and was not waited for has no number, and then the streams end.
        if (patience.ends(processorTime(child.id orelse break null) orelse continue, said)) break .slow;
    };
    if (limit == null) try both.checkAnyError();
    return .{
        .end = if (limit) |l| .{ .limit = l } else .{ .term = try child.wait(io) },
        .stdout = try both.toOwnedSlice(0),
        .stderr = try both.toOwnedSlice(1),
    };
}

fn wrapped(a: A, dir: S, real: S, args: []const S) ![]const S {
    const head = [_]S{ "/usr/bin/sandbox-exec", "-D", try std.fmt.allocPrint(a, "PROGRAM={s}", .{real}), "-D", try std.fmt.allocPrint(a, "PACKAGE={s}", .{dir}), "-p", profile, real };
    return std.mem.concat(a, S, &.{ &head, args });
}

/// A name for the internet is looked up through a socket that is a file.
const internet =
    \\
    \\(allow system-socket)
    \\(allow network-bind (local ip))
    \\(allow network-inbound (local ip))
    \\(allow network-outbound (remote ip) (literal "/private/var/run/mDNSResponder"))
    \\(allow file-read* (literal "/private/etc/hosts") (literal "/private/etc/resolv.conf") (literal "/private/etc/services")
    \\    (literal "/private/var/run/resolv.conf") (subpath "/private/etc/ssl"))
;

fn apple(a: A, io: Io, may: May, real: S, args: []const S, env: *const std.process.Environ.Map) !u8 {
    var rules = Io.Writer.Allocating.init(a);
    var words: std.ArrayList(S) = .empty;
    // The profile's own package is the program: all folders are given below.
    try words.appendSlice(a, &.{ "/usr/bin/sandbox-exec", "-D", try std.fmt.allocPrint(a, "PROGRAM={s}", .{real}), "-D", try std.fmt.allocPrint(a, "PACKAGE={s}", .{real}) });
    try rules.writer.writeAll(profile);
    // The last rule that fits decides. Nobody but its own package may change a program.
    try rules.writer.writeAll("\n(deny file-write* (literal (param \"PROGRAM\")))");
    if (may.net) try rules.writer.writeAll(internet);
    inline for (.{ .{ may.read, "R", "file-read*" }, .{ may.write, "W", "file-read* file-write*" } }) |kind| for (kind[0], 0..) |p, i| {
        try words.appendSlice(a, &.{ "-D", try std.fmt.allocPrint(a, kind[1] ++ "{d}={s}", .{ i, p }) });
        try rules.writer.print("\n(allow " ++ kind[2] ++ " (subpath (param \"" ++ kind[1] ++ "{d}\")))", .{i});
    };
    try words.appendSlice(a, &.{ "-p", rules.written(), real });
    try words.appendSlice(a, args);
    var child = try std.process.spawn(io, .{ .argv = words.items, .environ_map = env });
    defer child.kill(io);
    return switch (try child.wait(io)) {
        .exited => |code| code,
        .signal => |sig| ended(@intCast(@backingInt(sig))),
        .stopped, .unknown => error.AbnormalTermination,
    };
}

/// What Landlock can refuse. The rights of its third version, which are the lowest 15 bits.
const Rights = packed struct(u64) {
    execute: bool = false,
    write_file: bool = false,
    read_file: bool = false,
    read_dir: bool = false,
    remove_dir: bool = false,
    remove_file: bool = false,
    make_char: bool = false,
    make_dir: bool = false,
    make_reg: bool = false,
    make_sock: bool = false,
    make_fifo: bool = false,
    make_block: bool = false,
    make_sym: bool = false,
    refer: bool = false,
    truncate: bool = false,
    _: u49 = 0,

    const all: u64 = (1 << 15) - 1;
    const read: Rights = .{ .read_file = true, .read_dir = true };
};
const Grant = struct { path: [*:0]const u8, rights: Rights, required: bool = false };

/// Every call that a program may make. No list names a socket, a new process, another process, a key,
/// a mount, a trace or a ring of requests, which would go around this filter. Landlock does not see a
/// change of a file's mode, owner, times or attributes, so that needs an open file.
const calls =
    \\read write readv writev pread64 pwrite64 preadv pwritev preadv2 pwritev2 open openat openat2 creat close
    \\close_range lseek stat fstat lstat newfstatat statx statfs fstatfs access faccessat faccessat2 readlink
    \\readlinkat getcwd chdir fchdir getdents getdents64 mkdir mkdirat rmdir unlink unlinkat rename renameat
    \\renameat2 link linkat symlink symlinkat truncate ftruncate fallocate fsync fdatasync sync_file_range fadvise64
    \\readahead copy_file_range sendfile splice tee flock fcntl dup dup2 dup3 pipe pipe2 umask fchmod fchown
    \\fgetxattr fsetxattr getxattr listxattr flistxattr
    \\poll ppoll select pselect6 epoll_create epoll_create1 epoll_ctl epoll_wait epoll_pwait epoll_pwait2 eventfd
    \\eventfd2 timerfd_create timerfd_settime timerfd_gettime signalfd signalfd4 inotify_init inotify_init1
    \\inotify_add_watch inotify_rm_watch
    \\mmap munmap mprotect mremap madvise msync mincore mlock mlock2 munlock brk membarrier get_mempolicy
    \\futex futex_waitv set_robust_list get_robust_list set_tid_address rseq sched_yield sched_getaffinity
    \\sched_getparam sched_getscheduler exit exit_group execve wait4 waitid restart_syscall rt_sigaction
    \\rt_sigprocmask rt_sigreturn rt_sigpending rt_sigsuspend rt_sigtimedwait sigaltstack pause alarm getitimer
    \\setitimer timer_create timer_settime timer_gettime timer_getoverrun timer_delete nanosleep clock_nanosleep
    \\clock_gettime clock_getres gettimeofday time times getrusage getrlimit getpid getppid gettid getpgid getpgrp
    \\getsid getuid geteuid getgid getegid getresuid getresgid getgroups getpriority uname sysinfo getcpu getrandom
    \\prctl arch_prctl
;

/// Zig's own list of these does not compile.
const architecture: u32 = switch (builtin.cpu.arch) {
    .x86_64 => 0xC000003E,
    .aarch64 => 0xC00000B7,
    else => @compileError("no programs are built here"),
};

const Filter = extern struct {
    code: u16,
    yes: u8 = 0,
    no: u8 = 0,
    value: u32,

    const load = 0x20; // BPF_LD | BPF_W | BPF_ABS
    const equal = 0x15; // BPF_JMP | BPF_JEQ | BPF_K
    const any = 0x45; // BPF_JMP | BPF_JSET | BPF_K
    const end = 0x06; // BPF_RET | BPF_K
    const allow: Filter = .{ .code = end, .value = linux.SECCOMP.RET.ALLOW };
    const deny: Filter = .{ .code = end, .value = linux.SECCOMP.RET.ERRNO | @as(u32, @backingInt(linux.E.PERM)) };
    /// The low half of an argument.
    fn argument(i: u32) Filter {
        return .{ .code = load, .value = 16 + 8 * i };
    }
    /// Skips the next `skip` when the number is not this one.
    fn call(number: linux.SYS, skip: u8) Filter {
        return .{ .code = equal, .no = skip, .value = @intCast(@backingInt(number)) };
    }
};

/// `pid` is the process that installs it.
fn filter(a: A, pid: u32, net: bool) ![]const Filter {
    var out: std.ArrayList(Filter) = .empty;
    try out.appendSlice(a, &.{
        .{ .code = Filter.load, .value = 4 },
        .{ .code = Filter.equal, .yes = 1, .value = architecture },
        .{ .code = Filter.end, .value = linux.SECCOMP.RET.KILL_PROCESS },
        .{ .code = Filter.load, .value = 0 },
    });
    @setEvalBranchQuota(200_000);
    comptime var names = std.mem.tokenizeAny(u8, calls, " \n");
    inline while (comptime names.next()) |name| {
        // Arm64 never had the older ones.
        if (!@hasField(linux.syscalls.X64, name) and !@hasField(linux.syscalls.Arm64, name)) @compileError("no system call " ++ name);
        if (@hasField(linux.SYS, name)) try out.appendSlice(a, &.{ Filter.call(@field(linux.SYS, name), 1), .allow });
    }
    if (net) {
        // One that is a file, or netlink, would reach other processes and the system.
        try out.appendSlice(a, &.{ Filter.call(.socket, 5), .argument(0), .{ .code = Filter.equal, .yes = 1, .value = linux.AF.INET }, .{ .code = Filter.equal, .no = 1, .value = linux.AF.INET6 }, .allow, .deny });
        inline for (.{ .connect, .accept, .accept4, .bind, .listen, .getsockname, .getpeername, .getsockopt, .setsockopt, .sendto, .recvfrom, .sendmsg, .recvmsg, .sendmmsg, .recvmmsg, .shutdown, .socketpair }) |name| {
            try out.appendSlice(a, &.{ Filter.call(name, 1), .allow });
        }
    }
    // A thread, not a process. `clone3` hides its flags in memory, and libc knows how to do without it.
    try out.appendSlice(a, &.{
        Filter.call(.clone3, 1),                                       .{ .code = Filter.end, .value = linux.SECCOMP.RET.ERRNO | @as(u32, @backingInt(linux.E.NOSYS)) },
        Filter.call(.clone, 4),                                        .argument(0),
        .{ .code = Filter.any, .no = 1, .value = linux.CLONE.THREAD }, .allow,
        .deny,
    });
    // Characters put into the terminal would be read by the shell.
    try out.appendSlice(a, &.{
        Filter.call(.ioctl, 5), .argument(1),
        .{ .code = Filter.equal, .yes = 2, .value = 0x5412 }, // TIOCSTI
        .{ .code = Filter.equal, .yes = 1, .value = 0x541C }, // TIOCLINUX
        .allow,
        .deny,
    });
    // The limits of 0 are its own, but a signal to 0 reaches the compiler too.
    try out.appendSlice(a, &.{ Filter.call(.prlimit64, 5), .argument(0), .{ .code = Filter.equal, .yes = 1, .value = 0 }, .{ .code = Filter.equal, .no = 1, .value = pid }, .allow, .deny });
    inline for (.{ .kill, .tgkill }) |number| {
        try out.appendSlice(a, &.{ Filter.call(number, 4), .argument(0), .{ .code = Filter.equal, .no = 1, .value = pid }, .allow, .deny });
    }
    // Without a path it changes an open file.
    try out.appendSlice(a, &.{
        Filter.call(.utimensat, 6),                     .argument(1),
        .{ .code = Filter.equal, .no = 3, .value = 0 }, .{ .code = Filter.load, .value = 16 + 8 * 1 + 4 },
        .{ .code = Filter.equal, .no = 1, .value = 0 }, .allow,
        .deny,
    });
    try out.append(a, .deny);
    return out.items;
}

/// Where the child failed before it became the program.
const Failure = extern struct { step: Step, number: u32 };
const Step = enum(u32) { rules, path, privileges, landlock, filter, start };

fn landlock(a: A, io: Io, may: May, real: S, args: []const S, env: *const std.process.Environ.Map) !u8 {
    const argv = try a.allocSentinel(?[*:0]const u8, args.len + 1, null);
    argv[0] = try a.dupeSentinel(u8, real, 0);
    for (argv[1..], args) |*to, from| to.* = try a.dupeSentinel(u8, from, 0);
    var own: Rights = @bitCast(Rights.all);
    own.execute = false;
    own.make_char = false;
    own.make_block = false;
    const device: Rights = .{ .read_file = true, .write_file = true, .truncate = true };
    const loader: [*:0]const u8 = switch (builtin.cpu.arch) {
        .x86_64 => "/lib64/ld-linux-x86-64.so.2",
        .aarch64 => "/lib/ld-linux-aarch64.so.1",
        else => return error.GapConfinedRunner,
    };
    var grants: std.ArrayList(Grant) = .empty;
    try grants.appendSlice(a, &.{
        .{ .path = argv[0].?, .rights = .{ .execute = true, .read_file = true }, .required = true },
        // The kernel starts it for every program with libraries.
        .{ .path = loader, .rights = .{ .execute = true, .read_file = true } },
        .{ .path = "/lib", .rights = .read },
        .{ .path = "/lib64", .rights = .read },
        .{ .path = "/usr/lib", .rights = .read },
        .{ .path = "/usr/lib64", .rights = .read },
        .{ .path = "/usr/share", .rights = .read },
        .{ .path = "/etc/ld.so.cache", .rights = .{ .read_file = true } },
        .{ .path = "/etc/localtime", .rights = .{ .read_file = true } },
        .{ .path = "/dev/null", .rights = device },
        .{ .path = "/dev/tty", .rights = device },
        .{ .path = "/dev/zero", .rights = .{ .read_file = true } },
        .{ .path = "/dev/random", .rights = .{ .read_file = true } },
        .{ .path = "/dev/urandom", .rights = .{ .read_file = true } },
    });
    if (may.net) {
        for ([_][*:0]const u8{ "/etc/hosts", "/etc/resolv.conf", "/etc/nsswitch.conf", "/etc/gai.conf", "/etc/services" }) |p| try grants.append(a, .{ .path = p, .rights = .{ .read_file = true } });
        for ([_][*:0]const u8{ "/etc/ssl", "/etc/pki", "/etc/ca-certificates" }) |p| try grants.append(a, .{ .path = p, .rights = .read });
    }
    inline for (.{ .{ may.read, Rights.read }, .{ may.write, own } }) |kind| for (kind[0]) |p| {
        var rights: Rights = kind[1];
        // The kernel refuses the rights of a folder on a file.
        if ((try Io.Dir.cwd().statFile(io, p, .{})).kind != .directory) rights = .{ .read_file = true, .write_file = rights.write_file, .truncate = rights.truncate };
        try grants.append(a, .{ .path = try a.dupeSentinel(u8, p, 0), .rights = rights, .required = true });
    };
    // The child knows its number, and then writes it over this one.
    const unknown = std.math.maxInt(u32);
    const program = try a.dupe(Filter, try filter(a, unknown, may.net));
    // The child allocates nothing.
    const environ = try env.createPosixBlock(a, .{});

    var report: [2]linux.fd_t = undefined;
    if (linux.errno(linux.pipe2(&report, .{ .CLOEXEC = true })) != .SUCCESS) return error.ConfinedPipe;
    defer _ = linux.close(report[0]);
    const forked = linux.fork();
    if (forked == 0) become(report[1], grants.items, program, unknown, argv, environ.slice.ptr);
    _ = linux.close(report[1]);
    if (linux.errno(forked) != .SUCCESS) return error.ConfinedFork;
    const pid: linux.pid_t = @intCast(forked);

    var failure: Failure = undefined;
    const told = while (true) {
        const n = linux.read(report[0], @ptrCast(&failure), @sizeOf(Failure));
        switch (linux.errno(n)) {
            .SUCCESS => break n,
            .INTR => {},
            else => return error.ConfinedPipe,
        }
    };
    var status: u32 = 0;
    while (true) switch (linux.errno(linux.waitpid(pid, @ptrCast(&status), 0))) {
        .SUCCESS => break,
        .INTR => {},
        else => return error.ConfinedWait,
    };
    if (told != 0) {
        var buffer: [128]u8 = undefined;
        const text = try std.fmt.bufPrint(&buffer, "cannot confine the program: {t}: {t}\n", .{ failure.step, @as(linux.E, @fromBackingInt(@intCast(failure.number))) });
        try Io.File.stderr().writeStreamingAll(io, text);
        return error.ConfinementFailed;
    }
    if (linux.W.IFEXITED(status)) return linux.W.EXITSTATUS(status);
    return ended(status & 0x7f);
}

/// Only system calls: no other thread of the compiler lives here, and one may have held a lock.
fn become(report: linux.fd_t, grants: []const Grant, program: []Filter, unknown: u32, argv: [*:null]const ?[*:0]const u8, environ: [*:null]const ?[*:0]const u8) noreturn {
    const Report = struct {
        to: linux.fd_t,
        fn check(r: @This(), step: Step, result: usize) usize {
            const e = linux.errno(result);
            if (e == .SUCCESS) return result;
            const failure: Failure = .{ .step = step, .number = @backingInt(e) };
            _ = linux.write(r.to, @ptrCast(&failure), @sizeOf(Failure));
            linux.exit_group(127);
        }
    };
    const r: Report = .{ .to = report };
    const handled: u64 = Rights.all;
    const rules = r.check(.rules, linux.syscall3(.landlock_create_ruleset, @intFromPtr(&handled), @sizeOf(u64), 0));
    for (grants) |g| {
        const opened = linux.open(g.path, .{ .PATH = true, .CLOEXEC = true }, 0);
        if (!g.required and linux.errno(opened) == .NOENT) continue;
        // The kernel reads twelve bytes, without padding.
        var rule: [12]u8 = undefined;
        std.mem.writeInt(u64, rule[0..8], @bitCast(g.rights), .native);
        std.mem.writeInt(i32, rule[8..12], @intCast(r.check(.path, opened)), .native);
        const beneath = 1;
        _ = r.check(.path, linux.syscall4(.landlock_add_rule, rules, beneath, @intFromPtr(&rule), 0));
    }
    _ = r.check(.privileges, linux.prctl(@backingInt(linux.PR.SET_NO_NEW_PRIVS), 1, 0, 0, 0));
    _ = r.check(.landlock, linux.syscall2(.landlock_restrict_self, rules, 0));
    // What the compiler has open is not the program's.
    _ = r.check(.filter, linux.close_range(3, std.math.maxInt(linux.fd_t), .{ .UNSHARE = false, .CLOEXEC = true }));
    const pid: u32 = @intCast(linux.getpid());
    for (program) |*f| {
        if (f.code == Filter.equal and f.value == unknown) f.value = pid;
    }
    const prog: extern struct { len: u16, filter: [*]const Filter } = .{ .len = @intCast(program.len), .filter = program.ptr };
    _ = r.check(.filter, linux.seccomp(linux.SECCOMP.SET_MODE_FILTER, 0, &prog));
    _ = r.check(.start, linux.execve(argv[0].?, argv, environ));
    unreachable;
}

test "rust.check the filter of a confined program answers each call" {
    const t = std.testing;
    if (builtin.os.tag != .linux) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const program = try filter(arena.allocator(), 77, false);
    const allow = linux.SECCOMP.RET.ALLOW;
    const refused = Filter.deny.value;
    for ([_]struct { linux.SYS, [2]u64, u32 }{
        .{ .read, .{ 0, 0 }, allow },
        .{ .socket, .{ 2, 1 }, refused },
        .{ .ptrace, .{ 0, 0 }, refused },
        .{ .io_uring_setup, .{ 0, 0 }, refused },
        .{ .fchmodat, .{ 0, 0 }, refused },
        .{ .clone, .{ linux.CLONE.THREAD | linux.CLONE.VM, 0 }, allow },
        .{ .clone, .{ linux.CLONE.VM, 0 }, refused },
        .{ .clone3, .{ 0, 0 }, linux.SECCOMP.RET.ERRNO | 38 },
        .{ .ioctl, .{ 0, 0x5401 }, allow },
        .{ .ioctl, .{ 0, 0x5412 }, refused },
        .{ .ioctl, .{ 0, 0x541C }, refused },
        .{ .ioctl, .{ 0, (1 << 32) | 0x5412 }, refused },
        .{ .kill, .{ 77, 9 }, allow },
        .{ .kill, .{ 78, 9 }, refused },
        .{ .tgkill, .{ 77, 78 }, allow },
        .{ .kill, .{ 0, 9 }, refused },
        .{ .prlimit64, .{ 0, 0 }, allow },
        .{ .prlimit64, .{ 78, 0 }, refused },
        .{ .utimensat, .{ 3, 0 }, allow },
        .{ .utimensat, .{ 3, 4096 }, refused },
        .{ .utimensat, .{ 3, 1 << 32 }, refused },
    }) |row| {
        var data: [16]u32 = @splat(0);
        data[0] = @intCast(@backingInt(row[0]));
        data[1] = architecture;
        for (row[1], 0..) |argument, i| {
            data[4 + 2 * i] = @truncate(argument);
            data[5 + 2 * i] = @intCast(argument >> 32);
        }
        var at: usize = 0;
        var word: u32 = 0;
        const answer = while (true) : (at += 1) {
            const f = program[at];
            switch (f.code) {
                Filter.load => word = data[f.value / 4],
                Filter.equal => at += if (word == f.value) f.yes else f.no,
                Filter.any => at += if (word & f.value != 0) f.yes else f.no,
                Filter.end => break f.value,
                else => return error.InvalidFilter,
            }
        };
        t.expectEqual(row[2], answer) catch |err| {
            std.debug.print("{t} {any}\n", .{ row[0], row[1] });
            return err;
        };
    }
}
