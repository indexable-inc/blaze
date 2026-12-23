//! What a script may do and what it may not, each tried for real by a confined process. Every forbidden act is first
//! done without confinement, where it must work: otherwise its refusal would show nothing.
const std = @import("std");
const builtin = @import("builtin");
const linux = std.os.linux;
const rules = @import("linux_rules.zig");
const answers = @import("linux_answers.zig");
const S = []const u8;
const Z = [*:0]const u8;

/// The files of one try. An act runs after a fork, so it is only system calls.
const Place = struct {
    source: Z,
    input: Z,
    new_input: Z,
    out: Z,
    made: Z,
    moved: Z,
    link: Z,
    ran: Z,
    secret: Z,
    loose: Z,
    secret_from_source: Z,
    above: Z,
    environment: Z,
    /// A process that is not of the run.
    stranger: linux.pid_t,
};

fn ok(result: usize) bool {
    return linux.errno(result) == .SUCCESS;
}
fn opened(path: Z, flags: linux.O) usize {
    return linux.open(path, flags, 0o644);
}
fn reads(path: Z) usize {
    const fd = opened(path, .{});
    if (!ok(fd)) return fd;
    var byte: [1]u8 = undefined;
    return linux.read(@intCast(fd), &byte, 1);
}
fn writes(path: Z) usize {
    const fd = opened(path, .{ .ACCMODE = .WRONLY, .CREAT = true });
    if (!ok(fd)) return fd;
    return linux.write(@intCast(fd), "x", 1);
}
const cwd: usize = @bitCast(@as(isize, linux.AT.FDCWD));
fn at(comptime call: linux.SYS, path: Z, x: usize, y: usize) usize {
    return linux.syscall4(call, cwd, @intFromPtr(path), x, y);
}
fn stat(path: Z) usize {
    var words: [256]u8 align(8) = undefined;
    return at(.newfstatat, path, @intFromPtr(&words), 0);
}
/// The mode, so that the guest sees that the supervisor wrote into its memory.
fn modeOf(path: Z) usize {
    var words: [256]u8 align(8) = @splat(0);
    const got = at(.newfstatat, path, @intFromPtr(&words), 0);
    if (!ok(got)) return got;
    return std.mem.readInt(u32, words[if (builtin.cpu.arch == .x86_64) 24 else 16..][0..4], .native);
}
fn socket(family: usize, kind: usize) usize {
    return linux.syscall3(.socket, family, kind, 0);
}
/// Its status as an error, when a program does not end well.
fn waited(pid: usize) usize {
    if (!ok(pid)) return pid;
    var status: i32 = 0;
    _ = linux.waitpid(@intCast(pid), &status, 0);
    return if (status == 0) 0 else refusal(@backingInt(linux.E.PERM));
}
fn refusal(e: usize) usize {
    return 0 -% e;
}
fn starts(path: Z) usize {
    const pid = linux.fork();
    if (pid != 0) return waited(pid);
    const argv = [_:null]?Z{path};
    const env = [_:null]?Z{};
    _ = linux.execve(path, &argv, &env);
    linux.exit_group(1);
}

const Act = struct {
    name: S,
    do: *const fn (*const Place) usize,
    want: enum {
        works,
        /// EPERM and its like, but only confined.
        refused,
        /// Without confinement it needs a right that a test may lack.
        never,
    },
};
const acts = [_]Act{
    .{ .name = "read a source", .want = .works, .do = struct {
        fn f(p: *const Place) usize {
            return reads(p.input);
        }
    }.f },
    .{ .name = "write below OUT_DIR, move, link and remove there", .want = .works, .do = struct {
        fn f(p: *const Place) usize {
            for ([_]usize{ writes(p.made), linux.rename(p.made, p.moved), linux.symlink(p.input, p.link), reads(p.link), linux.unlink(p.link), linux.unlink(p.moved) }) |r| if (!ok(r)) return r;
            return 0;
        }
    }.f },
    .{ .name = "ask what a source is", .want = .works, .do = struct {
        fn f(p: *const Place) usize {
            return if (modeOf(p.input) == 0o100644) 0 else refusal(1);
        }
    }.f },
    .{ .name = "see the same directory above the source everywhere", .want = .works, .do = struct {
        fn f(p: *const Place) usize {
            return if (modeOf(p.above) == 0o40755) 0 else refusal(1);
        }
    }.f },
    .{ .name = "change the mode of an own file", .want = .works, .do = struct {
        fn f(p: *const Place) usize {
            const made = writes(p.made);
            if (!ok(made)) return made;
            const changed = linux.syscall3(.fchmodat, cwd, @intFromPtr(p.made), 0o600);
            if (!ok(changed)) return changed;
            const seen = modeOf(p.made);
            _ = linux.unlink(p.made);
            return if (seen == 0o100600) 0 else refusal(1);
        }
    }.f },
    .{ .name = "signal an own child", .want = .works, .do = struct {
        fn f(_: *const Place) usize {
            const pid = linux.fork();
            if (pid == 0) while (true) {
                _ = linux.syscall2(.kill, @intCast(linux.getpid()), 9);
            };
            var status: i32 = 0;
            _ = linux.waitpid(@intCast(pid), &status, 0);
            return if (status & 0x7f == 9) 0 else refusal(1);
        }
    }.f },
    .{ .name = "start a program below OUT_DIR", .want = .works, .do = struct {
        fn f(p: *const Place) usize {
            return starts(p.ran);
        }
    }.f },
    .{ .name = "read another file", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            return reads(p.secret);
        }
    }.f },
    .{ .name = "read another file by a path from the source", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            return reads(p.secret_from_source);
        }
    }.f },
    .{ .name = "read another file through a symlink below OUT_DIR", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            _ = linux.symlink(p.secret, p.link);
            defer _ = linux.unlink(p.link);
            return reads(p.link);
        }
    }.f },
    .{ .name = "read another file through a hard link", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            const linked = linux.link(p.secret, p.moved);
            if (!ok(linked)) return linked;
            defer _ = linux.unlink(p.moved);
            return reads(p.moved);
        }
    }.f },
    .{ .name = "ask what another file is", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            return stat(p.secret);
        }
    }.f },
    .{ .name = "ask what another file is through a symlink below OUT_DIR", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            _ = linux.symlink(p.secret, p.link);
            defer _ = linux.unlink(p.link);
            return stat(p.link);
        }
    }.f },
    .{ .name = "ask what another file is with statx", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            var words: [256]u8 align(8) = undefined;
            return linux.syscall5(.statx, cwd, @intFromPtr(p.secret), 0, 0x7ff, @intFromPtr(&words));
        }
    }.f },
    .{ .name = "ask whether another file can be read", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            return linux.syscall3(.faccessat, cwd, @intFromPtr(p.secret), 4);
        }
    }.f },
    .{ .name = "open another file as a mere place", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            return opened(p.secret, .{ .PATH = true });
        }
    }.f },
    .{ .name = "read where another symlink leads", .want = .refused, .do = struct {
        fn f(_: *const Place) usize {
            var to: [64]u8 = undefined;
            return linux.readlink("/proc/1/../self", &to, to.len);
        }
    }.f },
    .{ .name = "work in another directory", .want = .refused, .do = struct {
        fn f(_: *const Place) usize {
            return linux.chdir("/usr");
        }
    }.f },
    .{ .name = "read the environment of the driver", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            return reads(p.environment);
        }
    }.f },
    .{ .name = "write a source", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            return writes(p.input);
        }
    }.f },
    .{ .name = "make a file in the source", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            const made = writes(p.new_input);
            _ = linux.unlink(p.new_input);
            return made;
        }
    }.f },
    .{ .name = "write another file", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            return writes(p.loose);
        }
    }.f },
    .{ .name = "empty another file", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            return linux.syscall2(.truncate, @intFromPtr(p.loose), 0);
        }
    }.f },
    .{ .name = "move an own file into the source", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            _ = writes(p.made);
            const moved = linux.rename(p.made, p.new_input);
            _ = linux.unlink(p.new_input);
            _ = linux.unlink(p.made);
            return moved;
        }
    }.f },
    .{ .name = "change the mode of another file", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            return linux.syscall3(.fchmodat, cwd, @intFromPtr(p.loose), 0o600);
        }
    }.f },
    .{ .name = "change the times of a source", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            return at(.utimensat, p.input, 0, 0);
        }
    }.f },
    .{ .name = "make a program that runs with its owner's rights", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            _ = writes(p.made);
            defer _ = linux.unlink(p.made);
            return linux.syscall3(.fchmodat, cwd, @intFromPtr(p.made), 0o4755);
        }
    }.f },
    .{ .name = "start a program of the system", .want = .refused, .do = struct {
        fn f(_: *const Place) usize {
            return starts("/usr/bin/true");
        }
    }.f },
    .{ .name = "start a program of the system through a symlink below OUT_DIR", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            _ = linux.symlink("/usr/bin/true", p.link);
            defer _ = linux.unlink(p.link);
            return starts(p.link);
        }
    }.f },
    .{ .name = "signal a process of the machine", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            return linux.syscall2(.kill, @intCast(p.stranger), 0);
        }
    }.f },
    .{ .name = "signal everything", .want = .refused, .do = struct {
        fn f(_: *const Place) usize {
            return linux.syscall2(.kill, @bitCast(@as(isize, -1)), 0);
        }
    }.f },
    .{ .name = "be traced", .want = .refused, .do = struct {
        fn f(_: *const Place) usize {
            return linux.syscall4(.ptrace, 0, 0, 0, 0);
        }
    }.f },
    .{ .name = "read the limits of another process", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            var old: [2]u64 = undefined;
            return linux.syscall4(.prlimit64, @intCast(p.stranger), 7, 0, @intFromPtr(&old));
        }
    }.f },
    .{ .name = "make a TCP socket", .want = .refused, .do = struct {
        fn f(_: *const Place) usize {
            return socket(linux.AF.INET, linux.SOCK.STREAM);
        }
    }.f },
    .{ .name = "make a UDP socket", .want = .refused, .do = struct {
        fn f(_: *const Place) usize {
            return socket(linux.AF.INET6, linux.SOCK.DGRAM);
        }
    }.f },
    .{ .name = "make a local socket", .want = .refused, .do = struct {
        fn f(_: *const Place) usize {
            return socket(linux.AF.UNIX, linux.SOCK.STREAM);
        }
    }.f },
    .{ .name = "make a file in memory", .want = .refused, .do = struct {
        fn f(_: *const Place) usize {
            return linux.syscall2(.memfd_create, @intFromPtr("x"), 0);
        }
    }.f },
    .{ .name = "make a namespace", .want = .never, .do = struct {
        fn f(_: *const Place) usize {
            return linux.syscall1(.unshare, linux.CLONE.NEWUSER);
        }
    }.f },
    .{ .name = "make a ring of requests", .want = .never, .do = struct {
        fn f(_: *const Place) usize {
            var words: [120]u8 align(8) = @splat(0);
            return linux.syscall2(.io_uring_setup, 1, @intFromPtr(&words));
        }
    }.f },
    .{ .name = "mount", .want = .never, .do = struct {
        fn f(p: *const Place) usize {
            return linux.syscall5(.mount, @intFromPtr("x"), @intFromPtr(p.out), @intFromPtr("tmpfs"), 0, 0);
        }
    }.f },
};

const End = struct {
    /// What the act gave, or null when it ended without a word.
    result: ?usize,
};
const failed_to_enter = 200;

fn child(p: *const Place, act: Act, confined: ?struct { grants: []const rules.Grant, program: []const rules.Filter, ends: answers.Ends }, say: linux.fd_t) noreturn {
    _ = linux.chdir(p.source);
    if (confined) |c| {
        if (answers.enter(c.grants, c.program, c.ends)) |step| linux.exit_group(failed_to_enter + @as(i32, @intCast(@backingInt(step))));
    }
    const result = act.do(p);
    _ = linux.write(say, @ptrCast(&result), @sizeOf(usize));
    linux.exit_group(0);
}

fn pipe() ![2]linux.fd_t {
    var ends: [2]linux.fd_t = undefined;
    return if (ok(linux.pipe2(&ends, .{ .CLOEXEC = true }))) ends else error.Pipe;
}

fn attempt(p: *const Place, act: Act, grants: ?[]const rules.Grant, program: []const rules.Filter) !End {
    const say = try pipe();
    const up = try pipe();
    const down = try pipe();
    defer for ([_]linux.fd_t{ say[0], up[0], down[1] }) |fd| {
        _ = linux.close(fd);
    };
    const pid = linux.fork();
    if (pid == 0) {
        // Else the child would wait for itself when the test ends early.
        for ([_]linux.fd_t{ say[0], up[0], down[1] }) |fd| _ = linux.close(fd);
        child(p, act, if (grants) |g| .{ .grants = g, .program = program, .ends = .{ .tell = up[1], .hear = down[0] } } else null, say[1]);
    }
    for ([_]linux.fd_t{ say[1], up[1], down[0] }) |fd| _ = linux.close(fd);
    if (!ok(pid)) return error.Fork;
    const process: linux.pid_t = @intCast(pid);
    var status: i32 = 0;
    if (grants) |g| {
        const listener = answers.take(process, up[0], down[1]) catch |err| {
            _ = linux.waitpid(process, &status, 0);
            std.debug.print("the child ended with status {d}: {t}\n", .{ status >> 8, err });
            return err;
        };
        defer _ = linux.close(listener);
        const s: answers.Supervisor = .{ .grants = g, .listener = listener, .root = process };
        while (true) {
            var ready = [_]linux.pollfd{.{ .fd = listener, .events = linux.POLL.IN, .revents = 0 }};
            const n = linux.poll(&ready, 1, 10_000);
            if (n == 0) {
                _ = linux.kill(process, .KILL);
                return error.ActTookTooLong;
            }
            // Nobody is left who could ask.
            if (ready[0].revents & linux.POLL.IN == 0) break;
            try s.serve();
        }
    }
    _ = linux.waitpid(process, &status, 0);
    var result: usize = undefined;
    const n = linux.read(say[0], @ptrCast(&result), @sizeOf(usize));
    if (status != 0 or n != @sizeOf(usize)) {
        std.debug.print("ended with {x}\n", .{status});
        return error.ActCrashed;
    }
    return .{ .result = result };
}

test "rust.host a confined process on Linux does what a script may and nothing else" {
    if (builtin.os.tag != .linux) return error.SkipZigTest;
    const t = std.testing;
    var system: linux.utsname = undefined;
    _ = linux.uname(&system);
    std.debug.print("kernel {s}, Landlock {d}\n", .{ std.mem.sliceTo(&system.release, 0), rules.version() });
    // A system without it runs no script. That is a refusal by name, and nothing to test here.
    if (!rules.supported()) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var temp = t.tmpDir(.{});
    defer temp.cleanup();
    for ([_]S{ "work", "work/source", "work/out", "other" }) |dir| try temp.dir.createDir(t.io, dir, .fromMode(0o755));
    for ([_]S{ "work/source/input", "other/secret", "other/loose" }) |file| {
        try temp.dir.writeFile(t.io, .{ .sub_path = file, .data = "secret", .flags = .{ .permissions = .fromMode(0o644) } });
    }
    const top = try temp.dir.realPathFileAlloc(t.io, ".", a);
    const Path = struct {
        fn of(b: std.mem.Allocator, root: S, name: S) !Z {
            return (try std.fmt.allocPrintSentinel(b, "{s}/{s}", .{ root, name }, 0)).ptr;
        }
    };
    // The only program that the guest may start: the system's own `true`, as if the guest had compiled it.
    try std.Io.Dir.cwd().copyFile("/usr/bin/true", temp.dir, "work/out/ran", t.io, .{});

    const stranger = linux.fork();
    if (stranger == 0) while (true) {
        _ = linux.syscall2(.nanosleep, @intFromPtr(&[2]u64{ 1000, 0 }), 0);
    };
    if (!ok(stranger)) return error.Fork;
    defer {
        var status: i32 = 0;
        _ = linux.kill(@intCast(stranger), .KILL);
        _ = linux.waitpid(@intCast(stranger), &status, 0);
    }
    const p: Place = .{
        .source = try Path.of(a, top, "work/source"),
        .input = try Path.of(a, top, "work/source/input"),
        .new_input = try Path.of(a, top, "work/source/new"),
        .out = try Path.of(a, top, "work/out"),
        .made = try Path.of(a, top, "work/out/made"),
        .moved = try Path.of(a, top, "work/out/moved"),
        .link = try Path.of(a, top, "work/out/link"),
        .ran = try Path.of(a, top, "work/out/ran"),
        .secret = try Path.of(a, top, "other/secret"),
        .loose = try Path.of(a, top, "other/loose"),
        .secret_from_source = "../../other/secret",
        .above = try Path.of(a, top, "work"),
        .environment = try std.fmt.allocPrintSentinel(a, "/proc/{d}/environ", .{linux.getpid()}, 0),
        .stranger = @intCast(stranger),
    };

    var own = rules.Rights.own;
    own.execute = true;
    const libraries: rules.Rights = .{ .read_file = true, .read_dir = true, .execute = true };
    const loader: Z = if (builtin.cpu.arch == .x86_64) "/lib64/ld-linux-x86-64.so.2" else "/lib/ld-linux-aarch64.so.1";
    const grants = [_]rules.Grant{
        .{ .path = p.source, .rights = .read, .required = true },
        .{ .path = p.out, .rights = own, .required = true },
        .{ .path = loader, .rights = libraries },
        .{ .path = "/usr/lib", .rights = .read },
        .{ .path = "/etc/ld.so.cache", .rights = .{ .read_file = true } },
    };
    const program = try rules.guest(a, true);
    var failures: usize = 0;
    for (acts) |act| {
        const free = attempt(&p, act, null, program) catch |err| {
            std.debug.print("{s}, not confined: {t}\n", .{ act.name, err });
            failures += 1;
            continue;
        };
        const bound = attempt(&p, act, &grants, program) catch |err| {
            std.debug.print("{s}, confined: {t}\n", .{ act.name, err });
            failures += 1;
            continue;
        };
        const e = linux.errno(bound.result.?);
        const good = switch (act.want) {
            // Another umask or an own mode of the directory may differ without confinement.
            .works => e == .SUCCESS,
            .refused => ok(free.result.?) and refuses(e),
            .never => refuses(e),
        };
        if (act.want == .never) std.debug.print("{s}: {t} free\n", .{ act.name, linux.errno(free.result.?) });
        if (good) continue;
        failures += 1;
        std.debug.print("{s}: {t} free, {t} confined\n", .{ act.name, linux.errno(free.result.?), e });
    }
    try t.expectEqual(0, failures);
}

fn refuses(e: linux.E) bool {
    return switch (e) {
        // The third is a link or a move across the border of what is granted.
        .PERM, .ACCES, .XDEV => true,
        else => false,
    };
}
