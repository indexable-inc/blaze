//! The supervisor's side of the calls that `linux_rules.zig` leaves to it. The guest waits in the kernel meanwhile.
//! The supervisor asks the system itself about a file that it opened itself, so nothing that the guest changes after a
//! check counts. A directory above a granted one has the same answer on every machine, as on macOS (`parents.c`).
const std = @import("std");
const builtin = @import("builtin");
const linux = std.os.linux;
const rules = @import("linux_rules.zig");
const S = []const u8;
const Fd = linux.fd_t;
const Pid = linux.pid_t;

const Notice = extern struct {
    id: u64,
    pid: u32,
    flags: u32,
    call: i32,
    arch: u32,
    ip: u64,
    args: [6]u64,
};
const Reply = extern struct { id: u64, value: i64 = 0, failed: i32 = 0, flags: u32 = 0 };
// SECCOMP_IOCTL_NOTIF_RECV, _SEND and _ID_VALID.
const receive = 0xC0502100;
const send = 0xC0182101;
const alive = 0x40082102;
comptime {
    std.debug.assert(@sizeOf(Notice) == 80 and @sizeOf(Reply) == 24);
}

const Call = enum { stat, lstat, newfstatat, statx, access, faccessat, faccessat2, readlink, readlinkat, chdir, chmod, fchmodat, fchmodat2, utimensat, kill, tkill, tgkill };
const at_cwd: u64 = @bitCast(@as(i64, linux.AT.FDCWD));

const Answer = union(enum) {
    value: i64,
    refused: linux.E,
    /// The kernel does what the guest asked. Only where its registers alone decide, or where a lie gains nothing.
    proceed,

    const done: Answer = .{ .value = 0 };
    fn of(result: usize) Answer {
        const e = linux.errno(result);
        return if (e == .SUCCESS) .{ .value = @intCast(result) } else .{ .refused = e };
    }
};

pub const Supervisor = struct {
    /// All of them canonical.
    grants: []const rules.Grant,
    listener: Fd,
    /// The guest's first process. The supervisor is the reaper of all that it starts.
    root: Pid,

    /// Waits for one call and answers it.
    pub fn serve(s: Supervisor) error{ SupervisorNotice, SupervisorReply }!void {
        var n: Notice = std.mem.zeroes(Notice);
        switch (linux.errno(linux.ioctl(s.listener, receive, @intFromPtr(&n)))) {
            .SUCCESS => {},
            // The caller ended before we looked.
            .NOENT, .INTR => return,
            else => return error.SupervisorNotice,
        }
        var reply: Reply = .{ .id = n.id };
        switch (s.answer(n)) {
            .value => |v| reply.value = v,
            .refused => |e| reply.failed = -@as(i32, @backingInt(e)),
            .proceed => reply.flags = 1,
        }
        switch (linux.errno(linux.ioctl(s.listener, send, @intFromPtr(&reply)))) {
            .SUCCESS, .NOENT => {},
            else => return error.SupervisorReply,
        }
    }

    fn answer(s: Supervisor, n: Notice) Answer {
        const number = std.enums.fromInt(linux.SYS, @as(usize, @intCast(n.call))) orelse return .{ .refused = .PERM };
        const call = std.meta.stringToEnum(Call, @tagName(number)) orelse return .{ .refused = .PERM };
        const x = n.args;
        const nofollow = linux.AT.SYMLINK_NOFOLLOW;
        const itself = linux.AT.EMPTY_PATH;
        return switch (call) {
            .kill => s.signal(@bitCast(@as(u32, @truncate(x[0])))),
            .tkill, .tgkill => s.signal(@max(1, @as(i32, @bitCast(@as(u32, @truncate(x[0])))))),
            .stat => s.stat(n, at_cwd, x[0], x[1], 0),
            .lstat => s.stat(n, at_cwd, x[0], x[1], nofollow),
            .newfstatat => s.stat(n, x[0], x[1], x[2], x[3]),
            .statx => s.statx(n, x),
            .access => s.access(n, at_cwd, x[0], x[1], 0),
            .faccessat => s.access(n, x[0], x[1], x[2], 0),
            .faccessat2 => s.access(n, x[0], x[1], x[2], x[3]),
            .readlink => s.readlink(n, at_cwd, x[0], x[1], x[2]),
            .readlinkat => s.readlink(n, x[0], x[1], x[2], x[3]),
            .chdir => blk: {
                const file = switch (s.find(n, at_cwd, x[0], 0)) {
                    .file => |f| f,
                    .above => return .{ .refused = .PERM },
                    .refused => |e| return .{ .refused = e },
                };
                _ = linux.close(file.fd);
                // A changed path would only be a place from which the next call is judged again.
                break :blk .proceed;
            },
            .chmod => s.chmod(n, at_cwd, x[0], x[1], 0),
            .fchmodat => s.chmod(n, x[0], x[1], x[2], 0),
            .fchmodat2 => s.chmod(n, x[0], x[1], x[2], x[3]),
            // Without a path it changes an open file.
            .utimensat => if (x[1] == 0) .proceed else blk: {
                const file = switch (s.find(n, x[0], x[1], x[3] & (nofollow | itself))) {
                    .file => |f| f,
                    .above => return .{ .refused = .PERM },
                    .refused => |e| return .{ .refused = e },
                };
                defer _ = linux.close(file.fd);
                if (!file.writable) return .{ .refused = .PERM };
                var times: [32]u8 align(8) = undefined;
                if (x[2] != 0 and !read(n.pid, x[2], &times)) return .{ .refused = .FAULT };
                break :blk .of(linux.syscall4(.utimensat, fdArg(file.fd), @intFromPtr(""), if (x[2] == 0) 0 else @intFromPtr(&times), itself));
            },
        };
    }

    /// Only to a process of this run. A signal to the own group is one, because the guest began a session.
    fn signal(s: Supervisor, to: i32) Answer {
        if (to == 0) return .proceed;
        if (to == -1 or to == std.math.minInt(i32)) return .{ .refused = .PERM };
        return if (s.ours(if (to < 0) -to else to)) .proceed else .{ .refused = .PERM };
    }

    /// A process whose own parent ended is a child of the supervisor.
    pub fn ours(s: Supervisor, process: Pid) bool {
        const self = linux.getpid();
        var pid = process;
        // Longer than any chain, but a process that ends while we look can not hold us.
        for (0..4096) |_| {
            if (pid == s.root) return true;
            if (pid <= 1) return false;
            const parent = parentOf(pid) orelse return false;
            if (parent == self) return true;
            pid = parent;
        }
        return false;
    }

    const File = struct { fd: Fd, writable: bool };
    const Found = union(enum) {
        file: File,
        /// A directory above a granted one.
        above,
        refused: linux.E,
    };
    /// The file that the guest names. `flags` are those of the `*at` calls.
    fn find(s: Supervisor, n: Notice, dir: u64, path_at: u64, flags: u64) Found {
        var name: [4096]u8 = undefined;
        const path = readText(n.pid, path_at, &name) orelse return .{ .refused = .FAULT };
        const at: i32 = @bitCast(@as(u32, @truncate(dir)));
        var buffer: [64]u8 = undefined;
        if (path.len == 0) {
            if (flags & linux.AT.EMPTY_PATH == 0) return .{ .refused = .NOENT };
            // What it holds open was judged when it opened it.
            const from = if (at == linux.AT.FDCWD) print(&buffer, "/proc/{d}/cwd", .{n.pid}) else print(&buffer, "/proc/{d}/fd/{d}", .{ n.pid, at });
            const opened = linux.open(from, .{ .PATH = true, .CLOEXEC = true }, 0);
            if (linux.errno(opened) != .SUCCESS) return .{ .refused = .BADF };
            return .{ .file = .{ .fd = @intCast(opened), .writable = false } };
        }
        var base: Fd = linux.AT.FDCWD;
        defer if (base >= 0) {
            _ = linux.close(base);
        };
        if (path[0] != '/') {
            const from = if (at == linux.AT.FDCWD) print(&buffer, "/proc/{d}/cwd", .{n.pid}) else print(&buffer, "/proc/{d}/fd/{d}", .{ n.pid, at });
            const opened = linux.open(from, .{ .PATH = true, .DIRECTORY = true, .CLOEXEC = true }, 0);
            if (linux.errno(opened) != .SUCCESS) return .{ .refused = if (linux.errno(opened) == .NOTDIR) .NOTDIR else .BADF };
            base = @intCast(opened);
        }
        const opened = linux.openat(base, path, .{ .PATH = true, .CLOEXEC = true, .NOFOLLOW = flags & linux.AT.SYMLINK_NOFOLLOW != 0 }, 0);
        // A missing file is one also where nothing is granted. So it is on macOS.
        if (linux.errno(opened) != .SUCCESS) return .{ .refused = linux.errno(opened) };
        const fd: Fd = @intCast(opened);
        // The number could be another process's by now.
        if (linux.errno(linux.ioctl(s.listener, alive, @intFromPtr(&n.id))) != .SUCCESS) {
            _ = linux.close(fd);
            return .{ .refused = .PERM };
        }
        var place: [4096]u8 = undefined;
        const length = linux.readlink(print(&buffer, "/proc/self/fd/{d}", .{fd}), &place, place.len);
        const real: S = if (linux.errno(length) == .SUCCESS and length < place.len) place[0..length] else "";
        const how = s.judge(real);
        if (how == .granted) return .{ .file = .{ .fd = fd, .writable = how.granted } };
        _ = linux.close(fd);
        return if (how == .above) .above else .{ .refused = .PERM };
    }

    const Judged = union(enum) {
        /// Whether to change it, too.
        granted: bool,
        above,
        no,
    };
    fn judge(s: Supervisor, real: S) Judged {
        var out: Judged = .no;
        for (s.grants) |g| {
            const root = std.mem.span(g.path);
            if (within(real, root)) {
                if (g.rights.write_file and g.rights.make_reg) return .{ .granted = true };
                out = .{ .granted = false };
            } else if (out == .no and within(root, real)) out = .above;
        }
        return out;
    }

    fn stat(s: Supervisor, n: Notice, dir: u64, path: u64, to: u64, flags: u64) Answer {
        // struct stat of the kernel.
        const size = if (builtin.cpu.arch == .x86_64) 144 else 128;
        const mode = if (builtin.cpu.arch == .x86_64) 24 else 16;
        var words: [size]u8 align(8) = @splat(0);
        switch (s.find(n, dir, path, flags)) {
            .refused => |e| return .{ .refused = e },
            .above => std.mem.writeInt(u32, words[mode..][0..4], directory, .native),
            .file => |f| {
                defer _ = linux.close(f.fd);
                const got = linux.syscall4(.newfstatat, fdArg(f.fd), @intFromPtr(""), @intFromPtr(&words), linux.AT.EMPTY_PATH);
                if (linux.errno(got) != .SUCCESS) return .of(got);
            },
        }
        return if (write(n.pid, to, &words)) .done else .{ .refused = .FAULT };
    }
    const directory = 0o40755;

    fn statx(s: Supervisor, n: Notice, x: [6]u64) Answer {
        var words: [256]u8 align(8) = @splat(0);
        switch (s.find(n, x[0], x[1], x[2])) {
            .refused => |e| return .{ .refused = e },
            .above => {
                const basic = 0x7ff;
                std.mem.writeInt(u32, words[0..4], basic, .native);
                std.mem.writeInt(u16, words[28..30], directory, .native);
            },
            .file => |f| {
                defer _ = linux.close(f.fd);
                const got = linux.syscall5(.statx, fdArg(f.fd), @intFromPtr(""), linux.AT.EMPTY_PATH, x[3], @intFromPtr(&words));
                if (linux.errno(got) != .SUCCESS) return .of(got);
            },
        }
        return if (write(n.pid, x[4], &words)) .done else .{ .refused = .FAULT };
    }

    fn access(s: Supervisor, n: Notice, dir: u64, path: u64, mode: u64, flags: u64) Answer {
        const writes = 2;
        const searches = 1;
        switch (s.find(n, dir, path, flags & ~@as(u64, 0x200))) {
            .refused => |e| return .{ .refused = e },
            .above => return if (mode & ~@as(u64, searches) == 0) .done else .{ .refused = .ACCES },
            .file => |f| {
                defer _ = linux.close(f.fd);
                if (mode & writes != 0 and !f.writable) return .{ .refused = .ACCES };
                var buffer: [64]u8 = undefined;
                return .of(linux.syscall3(.faccessat, at_cwd, @intFromPtr(print(&buffer, "/proc/self/fd/{d}", .{f.fd}).ptr), mode));
            },
        }
    }

    fn readlink(s: Supervisor, n: Notice, dir: u64, path: u64, to: u64, size: u64) Answer {
        var name: [4096]u8 = undefined;
        var target: [4096]u8 = undefined;
        // How a program asks for its own file. Here `self` would be the supervisor.
        const own = std.mem.eql(u8, readText(n.pid, path, &name) orelse return .{ .refused = .FAULT }, "/proc/self/exe");
        var buffer: [64]u8 = undefined;
        const length = if (own) linux.readlink(print(&buffer, "/proc/{d}/exe", .{n.pid}), &target, target.len) else switch (s.find(n, dir, path, linux.AT.SYMLINK_NOFOLLOW | linux.AT.EMPTY_PATH)) {
            .refused => |e| return .{ .refused = e },
            .above => return .{ .refused = .INVAL },
            .file => |f| blk: {
                defer _ = linux.close(f.fd);
                break :blk linux.syscall4(.readlinkat, fdArg(f.fd), @intFromPtr(""), @intFromPtr(&target), target.len);
            },
        };
        if (linux.errno(length) != .SUCCESS) return .of(length);
        const given = @min(length, size);
        return if (write(n.pid, to, target[0..given])) .{ .value = @intCast(given) } else .{ .refused = .FAULT };
    }

    fn chmod(s: Supervisor, n: Notice, dir: u64, path: u64, mode: u64, flags: u64) Answer {
        const foreign_rights = 0o6000;
        if (mode & foreign_rights != 0) return .{ .refused = .PERM };
        switch (s.find(n, dir, path, flags)) {
            .refused => |e| return .{ .refused = e },
            .above => return .{ .refused = .PERM },
            .file => |f| {
                defer _ = linux.close(f.fd);
                if (!f.writable) return .{ .refused = .PERM };
                var buffer: [64]u8 = undefined;
                return .of(linux.syscall3(.fchmodat, at_cwd, @intFromPtr(print(&buffer, "/proc/self/fd/{d}", .{f.fd}).ptr), mode));
            },
        }
    }
};

fn within(path: S, root: S) bool {
    if (!std.mem.startsWith(u8, path, root)) return false;
    return path.len == root.len or root.len == 1 or path[root.len] == '/';
}

fn fdArg(fd: Fd) usize {
    return @intCast(fd);
}

/// Every caller's buffer has room for its words and three numbers.
fn print(buffer: []u8, comptime words: S, args: anytype) [:0]const u8 {
    return std.fmt.bufPrintSentinel(buffer, words, args, 0) catch unreachable;
}

fn parentOf(pid: Pid) ?Pid {
    var buffer: [64]u8 = undefined;
    const opened = linux.open(print(&buffer, "/proc/{d}/stat", .{pid}), .{ .CLOEXEC = true }, 0);
    if (linux.errno(opened) != .SUCCESS) return null;
    defer _ = linux.close(@intCast(opened));
    var text: [512]u8 = undefined;
    const n = linux.read(@intCast(opened), &text, text.len);
    if (linux.errno(n) != .SUCCESS) return null;
    // Its name can hold anything, also a parenthesis.
    const name_end = std.mem.findScalarLast(u8, text[0..n], ')') orelse return null;
    var words = std.mem.tokenizeScalar(u8, text[name_end + 1 .. n], ' ');
    _ = words.next();
    return std.fmt.parseInt(Pid, words.next() orelse return null, 10) catch null;
}

const Span = extern struct { base: usize, len: usize };
fn read(pid: u32, from: u64, to: []u8) bool {
    const here: Span = .{ .base = @intFromPtr(to.ptr), .len = to.len };
    const there: Span = .{ .base = @intCast(from), .len = to.len };
    return linux.syscall6(.process_vm_readv, pid, @intFromPtr(&here), 1, @intFromPtr(&there), 1, 0) == to.len;
}
fn write(pid: u32, to: u64, from: S) bool {
    if (from.len == 0) return true;
    const here: Span = .{ .base = @intFromPtr(from.ptr), .len = from.len };
    const there: Span = .{ .base = @intCast(to), .len = from.len };
    return linux.syscall6(.process_vm_writev, pid, @intFromPtr(&here), 1, @intFromPtr(&there), 1, 0) == from.len;
}
/// Page by page, because the next one may not be there.
fn readText(pid: u32, from: u64, to: *[4096]u8) ?[:0]const u8 {
    const page = 4096;
    var n: usize = 0;
    while (n < to.len) {
        const start = std.math.add(u64, from, n) catch return null;
        const part = to[n..][0..@min(to.len - n, page - start % page)];
        if (!read(pid, start, part)) return null;
        if (std.mem.findScalar(u8, part, 0)) |i| return to[0 .. n + i :0];
        n += part.len;
    }
    return null;
}

/// What a confined child does with its two ends.
pub const Ends = struct { tell: Fd, hear: Fd };
/// In the child: confined when it returns. `null`: no failure. Only system calls.
pub fn enter(grants: []const rules.Grant, program: []const rules.Filter, ends: Ends) ?rules.Step {
    if (linux.errno(linux.syscall0(.setsid)) != .SUCCESS) return .privileges;
    switch (rules.landlock(grants)) {
        .done => {},
        .failed => |f| return f.step,
    }
    const prog: extern struct { len: u16, filter: [*]const rules.Filter } = .{ .len = @intCast(program.len), .filter = program.ptr };
    const new_listener = 1 << 3;
    const listener = linux.seccomp(linux.SECCOMP.SET_MODE_FILTER, new_listener, &prog);
    if (linux.errno(listener) != .SUCCESS) return .filter;
    // Who holds it could answer its own questions, so it is gone before anything of the guest runs.
    const number: u32 = @intCast(listener);
    if (linux.write(ends.tell, @ptrCast(&number), 4) != 4) return .filter;
    var go: [1]u8 = undefined;
    if (linux.read(ends.hear, &go, 1) != 1) return .filter;
    _ = linux.close(@intCast(listener));
    return null;
}

/// In the supervisor: takes the listener of the child that `enter`s.
pub fn take(child: Pid, hear: Fd, tell: Fd) error{ NoListener, ChildFailed }!Fd {
    var number: u32 = undefined;
    if (linux.read(hear, @ptrCast(&number), 4) != 4) return error.ChildFailed;
    const process = linux.syscall2(.pidfd_open, @intCast(child), 0);
    if (linux.errno(process) != .SUCCESS) return error.NoListener;
    defer _ = linux.close(@intCast(process));
    const listener = linux.syscall3(.pidfd_getfd, process, number, 0);
    if (linux.errno(listener) != .SUCCESS) return error.NoListener;
    if (linux.write(tell, "g", 1) != 1) return error.ChildFailed;
    return @intCast(listener);
}

test {
    _ = @import("linux_acts.zig");
}
