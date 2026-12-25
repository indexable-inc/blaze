//! The supervisor's side of the calls that `linux_rules.zig` leaves to it. The guest waits in the kernel meanwhile.
//! The supervisor asks the system itself about a file that it opened itself, so nothing that the guest changes after a
//! check counts. A directory above a granted one has the same answer on every machine, as on macOS (`parents.c`).
const std = @import("std");
const builtin = @import("builtin");
const linux = std.os.linux;
const rules = @import("linux_rules.zig");
const Tree = @import("linux_tree.zig").Tree;
const S = []const u8;
const Fd = linux.fd_t;
const Pid = linux.pid_t;
const fmt = std.fmt;
const mem = std.mem;

const descriptor_of = "/proc/{d}/fd/{d}";
const own_descriptor = "/proc/self/fd/{d}";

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
const Give = extern struct { id: u64, flags: u32, from: u32, to: u32, to_flags: u32 };
// SECCOMP_IOCTL_NOTIF_ADDFD, _RECV, _SEND and _ID_VALID.
const put = 0x40182103;
const receive = 0xC0502100;
const send = 0xC0182101;
const valid = 0x40082102;
comptime {
    std.debug.assert(@sizeOf(Notice) == 80 and @sizeOf(Reply) == 24);
}

const Call = enum {
    open,
    openat,
    fork,
    vfork,
    clone,
    execve,
    stat,
    lstat,
    newfstatat,
    statx,
    access,
    faccessat,
    faccessat2,
    readlink,
    readlinkat,
    chdir,
    chmod,
    fchmod,
    fchmodat,
    fchmodat2,
    chown,
    lchown,
    fchown,
    fchownat,
    utimensat,
    setxattr,
    lsetxattr,
    fsetxattr,
    removexattr,
    lremovexattr,
    fremovexattr,
    kill,
    tkill,
    tgkill,
};
const at_cwd: u64 = @bitCast(@as(i64, linux.AT.FDCWD));

const Answer = union(enum) {
    value: i64,
    refused: linux.E,
    /// The kernel does what the guest asked. Only where its registers alone decide, or where a lie gains nothing.
    proceed,
    /// The guest gets this open file.
    file: struct { fd: Fd, close: bool, read_dir: bool },
    /// The run ends: one more process than a run may have.
    crowded,

    const done: Answer = .{ .value = 0 };

    fn of(result: usize) Answer {
        const e = linux.errno(result);
        return if (e == .SUCCESS) .{ .value = @intCast(result) } else .{ .refused = e };
    }
};

pub const Supervisor = struct {
    /// All of them canonical.
    grants: []const rules.Grant,
    /// What the guest knows by name, canonical. The directories above are there for it, and nothing more.
    known: []const S,
    listener: Fd,
    /// Null where the filter asks about no process.
    tree: ?*Tree,

    pub const Served = enum { served, crowded };

    /// Waits for one call and answers it.
    pub fn serve(s: Supervisor) !Served {
        var n: Notice = mem.zeroes(Notice);
        switch (linux.errno(linux.ioctl(s.listener, receive, @intFromPtr(&n)))) {
            .SUCCESS => {},
            // The caller ended before we looked.
            .NOENT, .INTR => return .served,
            else => return error.SupervisorNotice,
        }
        var reply: Reply = .{ .id = n.id };
        switch (try s.answer(n)) {
            .value => |v| reply.value = v,
            .refused => |e| reply.failed = -@as(i32, @backingInt(e)),
            .proceed => reply.flags = 1,
            .crowded => return .crowded,
            .file => |f| transfer: {
                defer _ = linux.close(f.fd);
                const and_answer = 2;
                const cloexec: u32 = @bitCast(linux.O{ .CLOEXEC = true });
                var give: Give = .{
                    .id = n.id,
                    .flags = and_answer,
                    .from = @intCast(f.fd),
                    .to = 0,
                    .to_flags = if (f.close) cloexec else 0,
                };
                var result = linux.errno(linux.ioctl(s.listener, put, @intFromPtr(&give)));
                // Older kernels use fget instead of fget_raw for ADDFD and reject O_PATH.
                // Reopen only a readable directory, relative to the descriptor we checked.
                if (result == .BADF and f.read_dir) {
                    const opened = linux.openat(f.fd, ".", .{ .DIRECTORY = true, .CLOEXEC = true }, 0);
                    if (linux.errno(opened) != .SUCCESS) {
                        reply.failed = -@as(i32, @backingInt(linux.errno(opened)));
                        break :transfer;
                    }
                    defer _ = linux.close(@intCast(opened));
                    give.from = @intCast(opened);
                    result = linux.errno(linux.ioctl(s.listener, put, @intFromPtr(&give)));
                }
                switch (result) {
                    .SUCCESS, .NOENT => return .served,
                    // It has as many files as it may.
                    .MFILE => reply.failed = -@as(i32, @backingInt(linux.E.MFILE)),
                    else => return error.SupervisorReply,
                }
            },
        }
        switch (linux.errno(linux.ioctl(s.listener, send, @intFromPtr(&reply)))) {
            .SUCCESS, .NOENT => return .served,
            else => return error.SupervisorReply,
        }
    }

    fn answer(s: Supervisor, n: Notice) !Answer {
        const number = std.enums.fromInt(linux.SYS, @as(usize, @intCast(n.call))) orelse return .{ .refused = .PERM };
        const call = std.meta.stringToEnum(Call, @tagName(number)) orelse return .{ .refused = .PERM };
        const x = n.args;
        const nofollow = linux.AT.SYMLINK_NOFOLLOW;
        const itself = linux.AT.EMPTY_PATH;
        return switch (call) {
            // Those of a thread do not come here.
            .fork, .vfork, .clone => if (try (s.tree orelse return .{ .refused = .PERM }).room())
                .proceed
            else
                .crowded,
            // Landlock says which. This only refuses one that has the rights of another user, although it would run
            // with the guest's.
            .execve => blk: {
                const file = switch (s.find(n, at_cwd, x[0], 0)) {
                    .file => |f| f,
                    .above => return .{ .refused = .ACCES },
                    .refused => |e| return .{ .refused = e },
                };
                defer _ = linux.close(file.fd);
                var words: Stat align(8) = undefined;
                const got = linux.syscall4(.newfstatat, fdArg(file.fd), @intFromPtr(""), @intFromPtr(&words), itself);
                if (linux.errno(got) != .SUCCESS) return .of(got);
                break :blk if (mem.readInt(u32, words[mode_at..][0..4], .native) & foreign_rights != 0)
                    .{ .refused = .PERM }
                else
                    .proceed;
            },
            .open => s.place(n, at_cwd, x[0], x[1]),
            .openat => s.place(n, x[0], x[1], x[2]),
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
            .chmod => s.setMode(s.find(n, at_cwd, x[0], 0), x[1]),
            .fchmod => s.setMode(s.held(n, x[0]), x[1]),
            .fchmodat => s.setMode(s.find(n, x[0], x[1], 0), x[2]),
            .fchmodat2 => s.setMode(s.find(n, x[0], x[1], x[3]), x[2]),
            .chown => s.setOwner(s.find(n, at_cwd, x[0], 0), x[1], x[2]),
            .lchown => s.setOwner(s.find(n, at_cwd, x[0], nofollow), x[1], x[2]),
            .fchown => s.setOwner(s.held(n, x[0]), x[1], x[2]),
            .fchownat => s.setOwner(s.find(n, x[0], x[1], x[4]), x[2], x[3]),
            .setxattr => s.attribute(n, s.find(n, at_cwd, x[0], 0), x[1], .{ .at = x[2], .size = x[3], .flags = x[4] }),
            .lsetxattr => s.attribute(n, s.find(n, at_cwd, x[0], nofollow), x[1], .{
                .at = x[2],
                .size = x[3],
                .flags = x[4],
            }),
            .fsetxattr => s.attribute(n, s.held(n, x[0]), x[1], .{ .at = x[2], .size = x[3], .flags = x[4] }),
            .removexattr => s.attribute(n, s.find(n, at_cwd, x[0], 0), x[1], null),
            .lremovexattr => s.attribute(n, s.find(n, at_cwd, x[0], nofollow), x[1], null),
            .fremovexattr => s.attribute(n, s.held(n, x[0]), x[1], null),
            // Without a path it changes an open file.
            .utimensat => blk: {
                const file = switch (if (x[1] == 0)
                    s.held(n, x[0])
                else
                    s.find(n, x[0], x[1], x[3] & (nofollow | itself))) {
                    .file => |f| f,
                    .above => return .{ .refused = .PERM },
                    .refused => |e| return .{ .refused = e },
                };
                defer _ = linux.close(file.fd);
                if (!file.access.writable) return .{ .refused = .PERM };
                var times: [32]u8 align(8) = undefined;
                if (x[2] != 0 and !read(n.pid, x[2], &times)) return .{ .refused = .FAULT };
                break :blk .of(linux.syscall4(
                    .utimensat,
                    fdArg(file.fd),
                    @intFromPtr(""),
                    if (x[2] == 0) 0 else @intFromPtr(&times),
                    itself,
                ));
            },
        };
    }

    /// Only to a process of this run. A signal to the own group is one, because the guest began a session.
    fn signal(s: Supervisor, to: i32) Answer {
        if (to == 0) return .proceed;
        if (to == -1 or to == std.math.minInt(i32)) return .{ .refused = .PERM };
        const tree = s.tree orelse return .{ .refused = .PERM };
        return if (tree.contains(if (to < 0) -to else to)) .proceed else .{ .refused = .PERM };
    }

    /// A file that is open as a mere place gives nothing but its name and what `stat` says.
    fn place(s: Supervisor, n: Notice, dir: u64, path: u64, flags: u64) Answer {
        const how: linux.O = @bitCast(@as(u32, @truncate(flags)));
        if (!how.PATH) return .{ .refused = .PERM };
        const file = switch (s.find(n, dir, path, if (how.NOFOLLOW) linux.AT.SYMLINK_NOFOLLOW else 0)) {
            .file => |f| f,
            .above => return .{ .refused = .ACCES },
            .refused => |e| return .{ .refused = e },
        };
        if (how.DIRECTORY and !isDirectory(file.fd)) {
            _ = linux.close(file.fd);
            return .{ .refused = .NOTDIR };
        }
        return .{ .file = .{
            .fd = file.fd,
            .close = how.CLOEXEC,
            .read_dir = how.DIRECTORY and file.access.read_dir,
        } };
    }

    const Access = struct { writable: bool = false, read_dir: bool = false };
    const File = struct { fd: Fd, access: Access = .{} };
    const Found = union(enum) {
        file: File,
        /// A directory above a granted one.
        above,
        refused: linux.E,
    };

    /// The file that the guest names. `flags` are those of the `*at` calls.
    fn find(s: Supervisor, n: Notice, dir: u64, path_at: u64, flags: u64) Found {
        var name: [4096]u8 = undefined;
        var other: [4096]u8 = undefined;
        const path = theirs(n.pid, readText(n.pid, path_at, &name) orelse return .{ .refused = .FAULT }, &other) orelse
            return .{ .refused = .NAMETOOLONG };
        const at: i32 = @bitCast(@as(u32, @truncate(dir)));
        var buffer: [64]u8 = undefined;
        if (path.len == 0) {
            if (flags & linux.AT.EMPTY_PATH == 0) return .{ .refused = .NOENT };
            // What it holds open it may look at, wherever that came from. Changing it is another question.
            const from = if (at == linux.AT.FDCWD)
                print(&buffer, "/proc/{d}/cwd", .{n.pid})
            else
                print(&buffer, descriptor_of, .{ n.pid, at });
            const opened = linux.open(from, .{ .PATH = true, .CLOEXEC = true }, 0);
            if (linux.errno(opened) != .SUCCESS) return .{ .refused = .BADF };
            if (!s.alive(n, @intCast(opened))) return .{ .refused = .PERM };
            const how = s.judge(whereabouts(@intCast(opened), &name));
            return .{ .file = .{ .fd = @intCast(opened), .access = if (how == .granted) how.granted else .{} } };
        }
        var base: Fd = linux.AT.FDCWD;
        defer if (base >= 0) {
            _ = linux.close(base);
        };
        if (path[0] != '/') {
            const from = if (at == linux.AT.FDCWD)
                print(&buffer, "/proc/{d}/cwd", .{n.pid})
            else
                print(&buffer, descriptor_of, .{ n.pid, at });
            const opened = linux.open(from, .{ .PATH = true, .DIRECTORY = true, .CLOEXEC = true }, 0);
            if (linux.errno(opened) != .SUCCESS) {
                return .{ .refused = if (linux.errno(opened) == .NOTDIR) .NOTDIR else .BADF };
            }
            base = @intCast(opened);
        }
        const opened = linux.openat(
            base,
            path,
            .{ .PATH = true, .CLOEXEC = true, .NOFOLLOW = flags & linux.AT.SYMLINK_NOFOLLOW != 0 },
            0,
        );
        // A missing file is one also where nothing is granted. So it is on macOS.
        if (linux.errno(opened) != .SUCCESS) return .{ .refused = linux.errno(opened) };
        return s.judged(n, @intCast(opened));
    }

    /// The file that the guest has open under this number. That it is open says nothing of what may be done with it: it
    /// can be open for reading only, or have come from outside, as a file that the shell made its input. The path is
    /// that by which it was opened, as for Landlock, so a second name elsewhere gives no right, and nothing of the
    /// guest's moves a file across the border of what it may write. What is judged here is also what is changed,
    /// whatever the guest does with its number meanwhile.
    fn held(s: Supervisor, n: Notice, number: u64) Found {
        var buffer: [64]u8 = undefined;
        const opened = linux.open(
            print(&buffer, descriptor_of, .{ n.pid, @as(u32, @truncate(number)) }),
            .{ .PATH = true, .CLOEXEC = true },
            0,
        );
        if (linux.errno(opened) != .SUCCESS) return .{ .refused = if (linux.errno(opened) == .NOENT) .BADF else .PERM };
        return s.judged(n, @intCast(opened));
    }

    /// Whether the guest still waits. If not, its number could be another process's by now, so `fd` is closed: it was
    /// opened through that number.
    fn alive(s: Supervisor, n: Notice, fd: Fd) bool {
        if (linux.errno(linux.ioctl(s.listener, valid, @intFromPtr(&n.id))) == .SUCCESS) return true;
        _ = linux.close(fd);
        return false;
    }

    fn judged(s: Supervisor, n: Notice, fd: Fd) Found {
        if (!s.alive(n, fd)) return .{ .refused = .PERM };
        var target: [4096]u8 = undefined;
        const how = s.judge(whereabouts(fd, &target));
        if (how == .granted) return .{ .file = .{ .fd = fd, .access = how.granted } };
        _ = linux.close(fd);
        return if (how == .above) .above else .{ .refused = .PERM };
    }

    const Judged = union(enum) {
        granted: Access,
        above,
        no,
    };

    fn judge(s: Supervisor, real: S) Judged {
        var out: Judged = .no;
        for (s.grants) |g| {
            const root = mem.span(g.path);
            if (within(real, root)) {
                if (out == .no) out = .{ .granted = .{} };
                if (g.rights.write_file and g.rights.make_reg) out.granted.writable = true;
                if (g.rights.read_dir) out.granted.read_dir = true;
            }
        }
        if (out == .no) for (s.known) |path| if (within(path, real)) return .above;
        return out;
    }

    fn stat(s: Supervisor, n: Notice, dir: u64, path: u64, to: u64, flags: u64) Answer {
        var words: Stat align(8) = @splat(0);
        switch (s.find(n, dir, path, flags)) {
            .refused => |e| return .{ .refused = e },
            .above => mem.writeInt(u32, words[mode_at..][0..4], directory, .native),
            .file => |f| {
                defer _ = linux.close(f.fd);
                const got = linux.syscall4(
                    .newfstatat,
                    fdArg(f.fd),
                    @intFromPtr(""),
                    @intFromPtr(&words),
                    linux.AT.EMPTY_PATH,
                );
                if (linux.errno(got) != .SUCCESS) return .of(got);
            },
        }
        return if (write(n.pid, to, &words)) .done else .{ .refused = .FAULT };
    }

    fn statx(s: Supervisor, n: Notice, x: [6]u64) Answer {
        var words: [256]u8 align(8) = @splat(0);
        switch (s.find(n, x[0], x[1], x[2])) {
            .refused => |e| return .{ .refused = e },
            .above => {
                const basic = 0x7ff;
                mem.writeInt(u32, words[0..4], basic, .native);
                mem.writeInt(u16, words[28..30], directory, .native);
            },
            .file => |f| {
                defer _ = linux.close(f.fd);
                const got = linux.syscall5(
                    .statx,
                    fdArg(f.fd),
                    @intFromPtr(""),
                    linux.AT.EMPTY_PATH,
                    x[3],
                    @intFromPtr(&words),
                );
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
                if (mode & writes != 0 and !f.access.writable) return .{ .refused = .ACCES };
                var buffer: [64]u8 = undefined;
                return .of(linux.syscall3(
                    .faccessat,
                    at_cwd,
                    @intFromPtr(print(&buffer, own_descriptor, .{f.fd}).ptr),
                    mode,
                ));
            },
        }
    }

    fn readlink(s: Supervisor, n: Notice, dir: u64, path: u64, to: u64, size: u64) Answer {
        var name: [4096]u8 = undefined;
        var target: [4096]u8 = undefined;
        // How a program asks for its own file, and for the path of one that it has open. Here `self` would be the
        // supervisor.
        const text = readText(n.pid, path, &name) orelse return .{ .refused = .FAULT };
        const own: ?S = mem.cutPrefix(u8, text, "/proc/self/");
        var buffer: [64]u8 = undefined;
        const length = if (own != null and mem.eql(u8, own.?, "exe"))
            linux.readlink(print(&buffer, "/proc/{d}/exe", .{n.pid}), &target, target.len)
        else if (own != null and
            mem.startsWith(u8, own.?, "fd/") and
            fmt.parseInt(u31, own.?[3..], 10) catch null != null)
            linux.readlink(
                print(&buffer, descriptor_of, .{ n.pid, fmt.parseInt(u31, own.?[3..], 10) catch unreachable }),
                &target,
                target.len,
            )
        else switch (s.find(n, dir, path, linux.AT.SYMLINK_NOFOLLOW | linux.AT.EMPTY_PATH)) {
            .refused => |e| return .{ .refused = e },
            .above => return .{ .refused = .INVAL },
            .file => |f| blk: {
                defer _ = linux.close(f.fd);
                const got = linux.syscall4(.readlinkat, fdArg(f.fd), @intFromPtr(""), @intFromPtr(&target), target.len);
                // Asked by our empty name, the kernel says NOENT of a file that is no link. The guest named the file,
                // and realpath, which asks of every part of a path, takes only INVAL to mean "no link".
                if (text.len != 0 and linux.errno(got) == .NOENT) return .{ .refused = .INVAL };
                break :blk got;
            },
        };
        if (linux.errno(length) != .SUCCESS) return .of(length);
        const given = @min(length, size);
        return if (write(n.pid, to, target[0..given])) .{ .value = @intCast(given) } else .{ .refused = .FAULT };
    }

    fn setMode(_: Supervisor, found: Found, mode: u64) Answer {
        if (mode & foreign_rights != 0) return .{ .refused = .PERM };
        switch (found) {
            .refused => |e| return .{ .refused = e },
            .above => return .{ .refused = .PERM },
            .file => |f| {
                defer _ = linux.close(f.fd);
                if (!f.access.writable) return .{ .refused = .PERM };
                var buffer: [64]u8 = undefined;
                return .of(linux.syscall3(
                    .fchmodat,
                    at_cwd,
                    @intFromPtr(print(&buffer, own_descriptor, .{f.fd}).ptr),
                    mode,
                ));
            },
        }
    }

    /// To nobody else, also where the person could give a file away.
    fn setOwner(_: Supervisor, found: Found, user_word: u64, group_word: u64) Answer {
        const user: u32 = @truncate(user_word);
        const group: u32 = @truncate(group_word);
        switch (found) {
            .refused => |e| return .{ .refused = e },
            .above => return .{ .refused = .PERM },
            .file => |f| {
                defer _ = linux.close(f.fd);
                const as_is = std.math.maxInt(u32);
                if (!f.access.writable or
                    (user != as_is and user != linux.geteuid()) or
                    (group != as_is and group != linux.getegid()))
                {
                    return .{ .refused = .PERM };
                }
                return .of(linux.fchownat(f.fd, "", user, group, linux.AT.EMPTY_PATH));
            },
        }
    }

    /// Only the program's own: the others hold who may read a file, and with whose rights a program runs.
    /// `null` removes it.
    fn attribute(
        _: Supervisor,
        n: Notice,
        found: Found,
        name_at: u64,
        to: ?struct { at: u64, size: u64, flags: u64 },
    ) Answer {
        switch (found) {
            .refused => |e| return .{ .refused = e },
            .above => return .{ .refused = .PERM },
            .file => |f| {
                defer _ = linux.close(f.fd);
                if (!f.access.writable) return .{ .refused = .PERM };
                var text: [4096]u8 = undefined;
                const name = readText(n.pid, name_at, &text) orelse return .{ .refused = .FAULT };
                if (!mem.startsWith(u8, name, "user.")) return .{ .refused = .PERM };
                var buffer: [64]u8 = undefined;
                const file = @intFromPtr(print(&buffer, own_descriptor, .{f.fd}).ptr);
                const given = to orelse return .of(linux.syscall2(.removexattr, file, @intFromPtr(name.ptr)));
                // The kernel takes no larger one.
                var value: [1 << 16]u8 = undefined;
                if (given.size > value.len) return .{ .refused = .@"2BIG" };
                const bytes = value[0..@intCast(given.size)];
                if (bytes.len != 0 and !read(n.pid, given.at, bytes)) return .{ .refused = .FAULT };
                return .of(linux.syscall5(
                    .setxattr,
                    file,
                    @intFromPtr(name.ptr),
                    @intFromPtr(bytes.ptr),
                    bytes.len,
                    given.flags,
                ));
            },
        }
    }
};

/// Answers a program that this process started, beside what this process does itself, until `end`.
pub const Beside = struct {
    thread: std.Thread,
    stop: Fd,

    /// The listener that the program put into the other end of `from` before it began. The grants stay until `end`.
    pub fn receive(grants: []const rules.Grant, from: Fd) !Beside {
        const listener = try receiveFile(from);
        errdefer _ = linux.close(listener);
        var ends: [2]Fd = undefined;
        if (linux.errno(linux.pipe2(&ends, .{ .CLOEXEC = true })) != .SUCCESS) return error.SupervisorPipe;
        errdefer for (ends) |fd| {
            _ = linux.close(fd);
        };
        return .{
            .thread = try .spawn(.{}, answerAll, .{
                Supervisor{ .grants = grants, .known = &.{}, .listener = listener, .tree = null },
                ends[0],
            }),
            .stop = ends[1],
        };
    }

    pub fn end(b: Beside) void {
        _ = linux.close(b.stop);
        b.thread.join();
    }

    /// Without a listener the kernel refuses what it would ask, so a fault here gives nothing away and holds nobody up.
    fn answerAll(s: Supervisor, stopped: Fd) void {
        defer _ = linux.close(stopped);
        defer _ = linux.close(s.listener);
        while (true) {
            var ready = [_]linux.pollfd{
                .{ .fd = s.listener, .events = linux.POLL.IN, .revents = 0 },
                .{ .fd = stopped, .events = linux.POLL.IN, .revents = 0 },
            };
            const n = linux.poll(&ready, ready.len, -1);
            if (linux.errno(n) == .INTR) continue;
            if (linux.errno(n) != .SUCCESS or ready[1].revents != 0) return;
            if (ready[0].revents & linux.POLL.IN == 0) return;
            _ = s.serve() catch |err| {
                std.debug.print("blaze: the program can no longer change the mode of a file: {t}\n", .{err});
                return;
            };
        }
    }
};

/// Of the kernel, and where its mode is.
pub const Stat = [if (builtin.cpu.arch == .x86_64) 144 else 128]u8;
pub const mode_at = if (builtin.cpu.arch == .x86_64) 24 else 16;
const directory = 0o40755;
const foreign_rights = rules.foreign_rights;

/// The path of a file that this process has open. Empty where it has none that could be granted.
fn whereabouts(fd: Fd, to: *[4096]u8) S {
    var buffer: [64]u8 = undefined;
    const length = linux.readlink(print(&buffer, own_descriptor, .{fd}), to, to.len);
    return if (linux.errno(length) == .SUCCESS and length < to.len) to[0..length] else "";
}

fn isDirectory(fd: Fd) bool {
    var words: Stat align(8) = undefined;
    const got = linux.syscall4(.newfstatat, fdArg(fd), @intFromPtr(""), @intFromPtr(&words), linux.AT.EMPTY_PATH);
    return linux.errno(got) == .SUCCESS and mem.readInt(u32, words[mode_at..][0..4], .native) & 0o170000 == 0o40000;
}

/// In a path of the guest `self` is the guest, and what it names as open is what it has open. libc changes the mode of
/// a file that it does not want to follow through such a path.
fn theirs(pid: u32, path: [:0]const u8, to: *[4096]u8) ?[:0]const u8 {
    for ([_][2]S{ .{ "/proc/self/", "" }, .{ "/proc/thread-self/", "" }, .{ "/dev/fd/", "fd/" } }) |known| {
        const rest = mem.cutPrefix(u8, path, known[0]) orelse continue;
        return fmt.bufPrintSentinel(to, "/proc/{d}/{s}{s}", .{ pid, known[1], rest }, 0) catch null;
    }
    return path;
}

test "rust.host a path of a guest names the guest's own open files" {
    const t = std.testing;
    var buffer: [4096]u8 = undefined;
    for ([_][2][:0]const u8{
        .{ "/proc/self/fd/3", "/proc/77/fd/3" },
        .{ "/proc/thread-self/fd/4", "/proc/77/fd/4" },
        .{ "/dev/fd/5", "/proc/77/fd/5" },
        .{ "/proc/selfish", "/proc/selfish" },
        .{ "a/proc/self/fd/3", "a/proc/self/fd/3" },
    }) |row|
        try t.expectEqualStrings(row[1], theirs(77, row[0], &buffer).?);
    const long = "/proc/self/" ++ @as([4090:0]u8, @splat('a'));
    try t.expectEqual(null, theirs(77, long, &buffer));
}

fn within(path: S, root: S) bool {
    if (!mem.startsWith(u8, path, root)) return false;
    return path.len == root.len or root.len == 1 or path[root.len] == '/';
}

fn fdArg(fd: Fd) usize {
    return @intCast(fd);
}

/// Every caller's buffer has room for its words and three numbers.
fn print(buffer: []u8, comptime words: S, args: anytype) [:0]const u8 {
    return fmt.bufPrintSentinel(buffer, words, args, 0) catch unreachable;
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
        if (mem.findScalar(u8, part, 0)) |i| return to[0 .. n + i :0];
        n += part.len;
    }
    return null;
}

const Files = extern struct { head: linux.cmsghdr, fd: Fd };

/// Only one system call, for a child after a fork.
pub fn sendFile(to: Fd, fd: Fd) usize {
    const byte = [1]u8{0};
    const part = [1]std.posix.iovec_const{.{ .base = &byte, .len = 1 }};
    const files: Files = .{
        .head = .{ .len = @offsetOf(Files, "fd") + @sizeOf(Fd), .level = linux.SOL.SOCKET, .type = linux.SCM.RIGHTS },
        .fd = fd,
    };
    return linux.sendmsg(
        to,
        &.{
            .name = null,
            .namelen = 0,
            .iov = &part,
            .iovlen = 1,
            .control = &files,
            .controllen = @sizeOf(Files),
            .flags = 0,
        },
        linux.MSG.NOSIGNAL,
    );
}

fn receiveFile(from: Fd) !Fd {
    var byte: [1]u8 = undefined;
    var part = [1]std.posix.iovec{.{ .base = &byte, .len = 1 }};
    var files: Files = undefined;
    var message: linux.msghdr = .{
        .name = null,
        .namelen = 0,
        .iov = &part,
        .iovlen = 1,
        .control = &files,
        .controllen = @sizeOf(Files),
        .flags = 0,
    };
    while (true) {
        const n = linux.recvmsg(from, &message, linux.MSG.CMSG_CLOEXEC);
        if (linux.errno(n) == .INTR) continue;
        if (linux.errno(n) != .SUCCESS or
            n != 1 or
            message.controllen < @offsetOf(Files, "fd") + @sizeOf(Fd) or
            files.head.type != linux.SCM.RIGHTS)
        {
            return error.NoListener;
        }
        return files.fd;
    }
}

/// What a confined child does with its two ends.
pub const Ends = struct { tell: Fd, hear: Fd };

/// In the child, which leads a session: confined when it returns. `null`: no failure. Only system calls.
pub fn enter(grants: []const rules.Grant, program: []const rules.Filter, ends: Ends) ?rules.Step {
    switch (rules.landlock(grants, false)) {
        .done => {},
        .failed => |f| return f.step,
    }
    const prog: extern struct {
        len: u16,
        filter: [*]const rules.Filter,
    } = .{ .len = @intCast(program.len), .filter = program.ptr };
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

/// Marks a word of the child that says why it failed, not which file its listener is.
pub const failed: u32 = 1 << 31;

/// In the supervisor: takes the listener of the child that `enter`s, or why there is none.
pub fn take(child: Pid, hear: Fd, tell: Fd) error{NoListener}!union(enum) { listener: Fd, failed: u32 } {
    var number: u32 = undefined;
    if (linux.read(hear, @ptrCast(&number), 4) != 4) return error.NoListener;
    if (number & failed != 0) return .{ .failed = number & ~failed };
    const process = linux.pidfd_open(child, 0);
    if (linux.errno(process) != .SUCCESS) return error.NoListener;
    defer _ = linux.close(@intCast(process));
    const listener = linux.syscall3(.pidfd_getfd, process, number, 0);
    if (linux.errno(listener) != .SUCCESS) return error.NoListener;
    if (linux.write(tell, "g", 1) != 1) return error.NoListener;
    return .{ .listener = @intCast(listener) };
}
