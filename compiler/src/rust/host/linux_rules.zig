//! What the Linux kernel refuses a confined program, without any privilege: files by Landlock, calls by a seccomp
//! filter. No namespaces, because Ubuntu since 23.10 keeps them from programs without a profile.
const std = @import("std");
const builtin = @import("builtin");
const linux = std.os.linux;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;

/// What Landlock can refuse. The rights of its third version, which are the lowest 15 bits.
pub const Rights = packed struct(u64) {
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

    pub const all: u64 = (1 << 15) - 1;
    const of_file: u64 = @bitCast(Rights{ .execute = true, .write_file = true, .read_file = true, .truncate = true });
    pub const read: Rights = .{ .read_file = true, .read_dir = true };
    /// A directory of its own: anything but devices and sockets.
    pub const own: Rights = .{
        .write_file = true,
        .read_file = true,
        .read_dir = true,
        .remove_dir = true,
        .remove_file = true,
        .make_dir = true,
        .make_reg = true,
        .make_sym = true,
        .refer = true,
        .truncate = true,
    };
};
/// Everything at and below `path`.
pub const Grant = struct { path: [*:0]const u8, rights: Rights, required: bool = false };

/// Where a child failed before it became the program.
pub const Step = enum(u32) { rules, path, privileges, landlock, filter, start };

/// Of Landlock, 0 where the system has none.
pub fn version() usize {
    const ask_version = 1;
    const got = linux.syscall3(.landlock_create_ruleset, 0, 0, ask_version);
    return if (linux.errno(got) == .SUCCESS) got else 0;
}

/// The third is the first that keeps a program from truncating files.
pub fn supported() bool {
    return version() >= 3;
}

/// Whether signals can stay among the processes of one confinement.
pub fn scopes() bool {
    return version() >= 6;
}

pub const Landlock = union(enum) { done, failed: struct { step: Step, result: usize } };

/// Confines the calling thread for good. Only system calls, as after a fork no other code is safe. With `scoped`, which
/// needs `scopes()`, it and what it starts signal only each other.
pub fn landlock(grants: []const Grant, scoped: bool) Landlock {
    const signals = 1 << 1;
    // Files, the network, and what stays inside. An older kernel only knows the first.
    const handled = [3]u64{ Rights.all, 0, signals };
    const set = linux.syscall3(
        .landlock_create_ruleset,
        @intFromPtr(&handled),
        if (scoped) @sizeOf([3]u64) else @sizeOf(u64),
        0,
    );
    if (linux.errno(set) != .SUCCESS) return .{ .failed = .{ .step = .rules, .result = set } };
    for (grants) |g| {
        // The kernel refuses the rights of a directory on a file.
        var opened = linux.open(g.path, .{ .PATH = true, .DIRECTORY = true, .CLOEXEC = true }, 0);
        const single = linux.errno(opened) == .NOTDIR;
        if (single) opened = linux.open(g.path, .{ .PATH = true, .CLOEXEC = true }, 0);
        if (!g.required and linux.errno(opened) == .NOENT) continue;
        if (linux.errno(opened) != .SUCCESS) return .{ .failed = .{ .step = .path, .result = opened } };
        // The kernel reads twelve bytes, without padding.
        var rule: [12]u8 = undefined;
        std.mem.writeInt(
            u64,
            rule[0..8],
            @as(u64, @bitCast(g.rights)) & if (single) Rights.of_file else Rights.all,
            .native,
        );
        std.mem.writeInt(i32, rule[8..12], @intCast(opened), .native);
        const beneath = 1;
        const added = linux.syscall4(.landlock_add_rule, set, beneath, @intFromPtr(&rule), 0);
        if (linux.errno(added) != .SUCCESS) return .{ .failed = .{ .step = .path, .result = added } };
        _ = linux.close(@intCast(opened));
    }
    const kept = linux.prctl(@backingInt(linux.PR.SET_NO_NEW_PRIVS), 1, 0, 0, 0);
    if (linux.errno(kept) != .SUCCESS) return .{ .failed = .{ .step = .privileges, .result = kept } };
    const done = linux.syscall2(.landlock_restrict_self, set, 0);
    if (linux.errno(done) != .SUCCESS) return .{ .failed = .{ .step = .landlock, .result = done } };
    _ = linux.close(@intCast(set));
    return .done;
}

/// Zig's own list of these does not compile.
pub const architecture: u32 = switch (builtin.cpu.arch) {
    .x86_64 => 0xC000003E,
    .aarch64 => 0xC00000B7,
    else => @compileError("no programs are built here"),
};

pub const Filter = extern struct {
    code: u16,
    yes: u8 = 0,
    no: u8 = 0,
    value: u32,

    pub const load = 0x20; // BPF_LD | BPF_W | BPF_ABS
    pub const equal = 0x15; // BPF_JMP | BPF_JEQ | BPF_K
    pub const any = 0x45; // BPF_JMP | BPF_JSET | BPF_K
    pub const end = 0x06; // BPF_RET | BPF_K
    pub const allow: Filter = .{ .code = end, .value = linux.SECCOMP.RET.ALLOW };
    pub const deny: Filter = refuse(.PERM);
    /// SECCOMP_RET_USER_NOTIF: `linux_answers.zig` answers it.
    pub const ask: Filter = .{ .code = end, .value = 0x7fc00000 };

    pub fn refuse(e: linux.E) Filter {
        return .{ .code = end, .value = linux.SECCOMP.RET.ERRNO | @as(u32, @backingInt(e)) };
    }

    /// The low half of an argument.
    pub fn argument(i: u32) Filter {
        return .{ .code = load, .value = 16 + 8 * i };
    }

    /// Skips the next `skip` when the number is not this one.
    pub fn call(number: linux.SYS, skip: u8) Filter {
        return .{ .code = equal, .no = skip, .value = @intCast(@backingInt(number)) };
    }
};
/// Ends a program that calls as one of another processor, and leaves the call's number to the rest.
pub const head = [_]Filter{
    .{ .code = Filter.load, .value = 4 },
    .{ .code = Filter.equal, .yes = 1, .value = architecture },
    .{ .code = Filter.end, .value = linux.SECCOMP.RET.KILL_PROCESS },
    .{ .code = Filter.load, .value = 0 },
};

/// The same answer to each call that `names` holds. Arm64 never had the older ones.
pub fn each(a: A, out: *ArrayList(Filter), comptime names: S, answer: Filter) !void {
    @setEvalBranchQuota(400_000);
    comptime var it = std.mem.tokenizeAny(u8, names, " \n");
    inline while (comptime it.next()) |name| {
        if (!@hasField(linux.syscalls.X64, name) and !@hasField(linux.syscalls.Arm64, name)) {
            @compileError("no system call " ++ name);
        }
        if (@hasField(linux.SYS, name)) try out.appendSlice(a, &.{ Filter.call(@field(linux.SYS, name), 1), answer });
    }
}

/// Asks what `program` asks and allows the rest. Installed first, it lets a process hand its listener on by calls that
/// `program` refuses.
pub fn asking(a: A, program: []const Filter) ![]const Filter {
    const out = try a.dupe(Filter, program);
    for (out) |*f| {
        if (f.code == Filter.end and f.value != Filter.ask.value) {
            f.* = .allow;
        }
    }
    return out;
}

/// The rest of `program` for the second filter. Where both ask, the kernel takes the newer one, which nobody listens
/// to, and the call fails. So only the first one asks, and an answer to ask counts more than one to allow.
pub fn refusing(a: A, program: []const Filter) ![]Filter {
    const out = try a.dupe(Filter, program);
    for (out) |*f| {
        if (f.code == Filter.end and f.value == Filter.ask.value) {
            f.* = .allow;
        }
    }
    return out;
}

/// What the kernel answers to a call with these words of `seccomp_data`.
pub fn judge(program: []const Filter, data: [16]u32) error{InvalidFilter}!u32 {
    var word: u32 = 0;
    var at: usize = 0;
    while (at < program.len) : (at += 1) {
        const f = program[at];
        switch (f.code) {
            Filter.load => word = data[f.value / 4],
            Filter.equal => at += if (word == f.value) f.yes else f.no,
            Filter.any => at += if (word & f.value != 0) f.yes else f.no,
            Filter.end => return f.value,
            else => return error.InvalidFilter,
        }
    }
    return error.InvalidFilter;
}

/// These change what a file is and not what it holds: its mode, owner, times and attributes. Landlock does not see
/// them, and the kernel only asks who owns the file: any file of this person would do, by its path or open for reading
/// alone. So `linux_answers.zig` makes the change, where the file lies in what may be written.
pub const changes =
    \\chmod fchmod fchmodat fchmodat2 chown lchown fchown fchownat utimensat
    \\setxattr lsetxattr fsetxattr removexattr lremovexattr fremovexattr
;
/// These say in memory what they ask for, where no filter sees it: new namespaces, a setuid file. They are answered as
/// by a kernel that is too old for them, and libc and our packages know how to do without.
pub const hidden = "clone3 openat2";
/// Setuid, setgid and sticky. With the first two others would run the file with this person's rights.
pub const foreign_rights = 0o7000;

/// Lets a program open and create files and make directories, but never one with `foreign_rights`. `place` is the
/// answer for a file that is open as a mere place.
pub fn opening(a: A, out: *ArrayList(Filter), place: Filter) !void {
    const path: u32 = @bitCast(linux.O{ .PATH = true });
    const creates = 0x400040; // O_CREAT __O_TMPFILE. Without them the mode is whatever the register holds.
    inline for (.{ .{ "open", 1 }, .{ "openat", 2 } }) |call| {
        if (@hasField(linux.SYS, call[0])) try out.appendSlice(a, &.{
            Filter.call(@field(linux.SYS, call[0]), 8),
            .argument(call[1]),
            .{ .code = Filter.any, .yes = 5, .value = path },
            .{ .code = Filter.any, .no = 2, .value = creates },
            .argument(call[1] + 1),
            .{ .code = Filter.any, .yes = 1, .value = foreign_rights },
            .allow,
            .deny,
            place,
        });
    }
    inline for (.{ .{ "creat", 1 }, .{ "mkdir", 1 }, .{ "mkdirat", 2 } }) |call| {
        if (@hasField(linux.SYS, call[0])) try out.appendSlice(a, &.{
            Filter.call(@field(linux.SYS, call[0]), 4),
            .argument(call[1]),
            .{ .code = Filter.any, .yes = 1, .value = foreign_rights },
            .allow,
            .deny,
        });
    }
}

/// Would send a signal of the program's choice to any process of this person, once a file is ready.
fn quiet(a: A, out: *ArrayList(Filter)) !void {
    const commands = [_]u32{ 8, 10, 15 }; // F_SETOWN F_SETSIG F_SETOWN_EX
    try out.appendSlice(a, &.{ Filter.call(.fcntl, commands.len + 3), .argument(1) });
    for (commands, 0..) |c, i| {
        try out.append(a, .{ .code = Filter.equal, .yes = @intCast(commands.len - i), .value = c });
    }
    try out.appendSlice(a, &.{ .allow, .deny });
}

/// Allows `ioctl` for these alone. Others, such as FS_IOC_SETFLAGS, change a file that is only open for reading, or put
/// characters into the terminal, which the shell would read. They are answered as by a file that knows none.
fn requests(a: A, out: *ArrayList(Filter), list: []const u32) !void {
    try out.appendSlice(a, &.{ Filter.call(.ioctl, @intCast(list.len + 3)), .argument(1) });
    for (list, 0..) |q, i| try out.append(a, .{ .code = Filter.equal, .yes = @intCast(list.len - i), .value = q });
    try out.appendSlice(a, &.{ Filter.refuse(.NOTTY), .allow });
}

/// Whether an open file is a terminal, its bytes, and two flags.
// TCGETS TIOCGWINSZ FIONREAD FIONBIO FIONCLEX FIOCLEX
const questions = [_]u32{ 0x5401, 0x5413, 0x541B, 0x5421, 0x5450, 0x5451 };
/// What the terminal does with what is typed, who has it, its size, and a file that shares the bytes of another, for
/// which the kernel wants one end open for reading and the other for writing.
const terminal = [_]u32{
    0x5402, 0x5403, 0x5404, 0x5409, 0x540A, 0x540B, // TCSETS TCSETSW TCSETSF TCSBRK TCXONC TCFLSH
    0x540F, 0x5410, 0x5411, 0x5414, 0x5429, // TIOCGPGRP TIOCSPGRP TIOCOUTQ TIOCSWINSZ TIOCGSID
    0x802C542A, 0x402C542B, 0x402C542C, 0x402C542D, // TCGETS2 TCSETS2 TCSETSW2 TCSETSF2
    0x40049409, 0x4020940D, // FICLONE FICLONERANGE
};
/// Names, numbers and addresses of the network's devices.
// SIOCATMARK SIOCGIFNAME SIOCGIFCONF SIOCGIFFLAGS SIOCGIFADDR SIOCGIFMTU SIOCGIFINDEX
const devices = [_]u32{ 0x8905, 0x8910, 0x8912, 0x8913, 0x8915, 0x8921, 0x8933 };

/// What ALSA asks of a device to play: Linux's `sound/asound.h`, version 2.0.18 of PCM and 2.0.9 of the control. All
/// that read samples, link two streams, or change, add or lock a setting of the card are left out.
const speaker = [_]u32{
    0x80044100, 0x81204101, 0x40044102, 0x40044103, 0x40044104, // PVERSION INFO TSTAMP TTSTAMP USER_PVERSION
    0xC2604110, 0xC2604111, 0x00004112, 0xC0884113, // HW_REFINE HW_PARAMS HW_FREE SW_PARAMS
    // STATUS DELAY HWSYNC SYNC_PTR STATUS_EXT CHANNEL_INFO
    0x80984120, 0x80084121, 0x00004122, 0xC0884123,
    0xC0984124, 0x80184132,
    0x00004140, 0x00004141, 0x00004142, 0x00004143, 0x00004144, // PREPARE RESET START DROP DRAIN
    0x40044145, 0x40084146, 0x00004147, 0x40084149, 0x40184150, 0x40184152, // PAUSE REWIND RESUME FORWARD WRITEI WRITEN
    // PVERSION CARD_INFO ELEM_LIST ELEM_INFO ELEM_READ SUBSCRIBE_EVENTS
    0x80045500, 0x81785501, 0xC0505510, 0xC1105511, 0xC4C85512, 0xC0045516,
    // TLV_READ PCM_NEXT_DEVICE PCM_INFO PCM_PREFER_SUBDEVICE POWER_STATE
    0xC008551A, 0x80045530, 0xC1205531, 0x40045532, 0x800455D1,
};

/// What a program reaches beside files.
pub const Reach = struct { net: bool = false, audio: bool = false };

/// What a program that `blaze run` or `blaze test` started does with a file, beside reading and writing it.
pub fn descriptors(a: A, out: *ArrayList(Filter), may: Reach) !void {
    try each(a, out, changes, .ask);
    try opening(a, out, .allow);
    try quiet(a, out);
    var list: ArrayList(u32) = .empty;
    try list.appendSlice(a, &(questions ++ terminal));
    if (may.net) try list.appendSlice(a, &devices);
    if (may.audio) try list.appendSlice(a, &speaker);
    try requests(a, out, list.items);
}

/// No list names a socket, a trace, a key, a mount, a namespace, a file in memory, or a ring of requests, which would
/// go around this filter. What no list names is refused.
const free =
    \\read write readv writev pread64 pwrite64 preadv pwritev preadv2 pwritev2 close
    \\close_range lseek fstat fchdir getcwd getdents getdents64 rmdir unlink unlinkat rename renameat
    \\renameat2 link linkat symlink symlinkat truncate ftruncate fallocate fsync fdatasync sync_file_range fadvise64
    \\readahead copy_file_range sendfile splice tee flock dup dup2 dup3 pipe pipe2 umask fstatfs
    \\fgetxattr flistxattr
    \\poll ppoll select pselect6 epoll_create epoll_create1 epoll_ctl epoll_wait epoll_pwait epoll_pwait2 eventfd
    \\eventfd2 timerfd_create timerfd_settime timerfd_gettime signalfd signalfd4
    \\mmap munmap mprotect mremap madvise msync mincore mlock mlock2 munlock brk membarrier get_mempolicy
    \\futex futex_waitv set_robust_list get_robust_list set_tid_address rseq sched_yield sched_getaffinity
    \\sched_getparam sched_getscheduler exit exit_group wait4 waitid restart_syscall rt_sigaction
    \\rt_sigprocmask rt_sigreturn setpgid setsid rt_sigpending rt_sigsuspend rt_sigtimedwait sigaltstack pause alarm getitimer
    \\setitimer timer_create timer_settime timer_gettime timer_getoverrun timer_delete nanosleep clock_nanosleep
    \\clock_gettime clock_getres gettimeofday time times getrusage getrlimit setrlimit getpid getppid gettid getpgid
    \\getpgrp getsid getuid geteuid getgid getegid getresuid getresgid getgroups getpriority uname sysinfo getcpu
    \\getrandom prctl arch_prctl
;
/// Landlock does not see these: they give or change what a file is, not what it holds, or reach a process.
const asked =
    \\stat lstat newfstatat statx access faccessat faccessat2 readlink readlinkat chdir
    \\kill tkill tgkill execve
;
/// The flags of `clone` for a new view of the system.
pub const namespaces = 0x7E020000;

/// Of a build script or a macro. Without `forks` it can only become another program that its grants let it start.
pub fn guest(a: A, forks: bool) ![]const Filter {
    var out: ArrayList(Filter) = .empty;
    try out.appendSlice(a, &head);
    try each(a, &out, free, .allow);
    try each(a, &out, asked ++ "\n" ++ changes, .ask);
    try quiet(a, &out);
    // The supervisor counts them.
    if (forks) try each(a, &out, "fork vfork", .ask);
    try each(a, &out, hidden, Filter.refuse(.NOSYS));
    try out.appendSlice(
        a,
        &.{
            Filter.call(.clone, 6),
            .argument(0),
            .{ .code = Filter.any, .yes = 3, .value = namespaces },
            .{ .code = Filter.any, .no = 1, .value = linux.CLONE.THREAD },
            .allow,
            if (forks) .ask else .deny,
            .deny,
        },
    );
    // Landlock lets everyone open a file as a mere place, and from there ask what it is.
    try opening(a, &out, .ask);
    // Its own limits, which it can only lower.
    try out.appendSlice(
        a,
        &.{ Filter.call(.prlimit64, 4), .argument(0), .{ .code = Filter.equal, .no = 1, .value = 0 }, .allow, .deny },
    );
    try requests(a, &out, &questions);
    try out.append(a, .deny);
    return out.items;
}
