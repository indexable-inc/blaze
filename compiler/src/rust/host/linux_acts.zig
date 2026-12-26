//! What a script may do and what it may not, each tried for real by a confined process. Every forbidden act is first
//! done without confinement, where it must work: otherwise its refusal would show nothing.
const std = @import("std");
const builtin = @import("builtin");
const linux = std.os.linux;
const rules = @import("linux_rules.zig");
const worker = @import("linux_worker.zig");
const mode_at = @import("linux_answers.zig").mode_at;
const S = []const u8;
const debug = std.debug;
const mem = std.mem;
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
    return mem.readInt(u32, words[mode_at..][0..4], .native);
}

/// The time of now, for an open file.
fn touch(fd: usize) usize {
    return linux.syscall4(.utimensat, fd, 0, 0, 0);
}

fn mark(fd: usize, name: Z) usize {
    return linux.syscall5(.fsetxattr, fd, @intFromPtr(name), @intFromPtr("x"), 1, 0);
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
    .{ .name = "read through a path-only directory as zig cc opens its library", .want = .works, .do = struct {
        fn f(p: *const Place) usize {
            const dir = opened(p.source, .{ .PATH = true, .DIRECTORY = true, .CLOEXEC = true });
            if (!ok(dir)) return dir;
            return linux.openat(@intCast(dir), "input", .{}, 0);
        }
    }.f },
    .{ .name = "write through a path-only directory with only a read grant", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            const dir = opened(p.source, .{ .PATH = true, .DIRECTORY = true, .CLOEXEC = true });
            if (!ok(dir)) return dir;
            return linux.openat(@intCast(dir), "input", .{ .ACCMODE = .WRONLY }, 0);
        }
    }.f },
    .{ .name = "write below OUT_DIR, move, link and remove there", .want = .works, .do = struct {
        fn f(p: *const Place) usize {
            for ([_]usize{
                writes(p.made), linux.rename(p.made, p.moved), linux.symlink(p.input, p.link),
                reads(p.link),  linux.unlink(p.link),          linux.unlink(p.moved),
            }) |r| {
                if (!ok(r)) return r;
            }
            return 0;
        }
    }.f },
    .{ .name = "ask what a source is", .want = .works, .do = struct {
        fn f(p: *const Place) usize {
            return if (modeOf(p.input) == 0o100644) 0 else refusal(1);
        }
    }.f },
    // realpath asks this of every part of a path, and takes only INVAL to mean "no link" (std's canonicalize).
    .{ .name = "ask whether a source and its directory are links, as realpath does", .want = .works, .do = struct {
        fn f(p: *const Place) usize {
            var target: [256]u8 = undefined;
            for ([_]Z{ p.input, p.source }) |path| {
                const got = linux.readlink(path, &target, target.len);
                if (linux.errno(got) != .INVAL) return if (ok(got)) refusal(1) else got;
            }
            return 0;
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
            if (pid == 0) {
                while (true) {
                    _ = linux.syscall2(.kill, @intCast(linux.getpid()), 9);
                }
            }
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
    .{
        .name = "change the mode, times, owner and attributes of an own file that is open for reading",
        .want = .works,
        .do = struct {
            fn f(p: *const Place) usize {
                const made = writes(p.made);
                if (!ok(made)) return made;
                defer _ = linux.unlink(p.made);
                const fd = opened(p.made, .{});
                if (!ok(fd)) return fd;
                for ([_]usize{
                    linux.fchmod(@intCast(fd), 0o600),
                    touch(fd),
                    linux.syscall3(.fchown, fd, linux.geteuid(), linux.getegid()),
                    mark(fd, "user.blaze"),
                }) |r| {
                    if (!ok(r)) return r;
                }
                return if (modeOf(p.made) == 0o100600) 0 else refusal(1);
            }
        }.f,
    },
    .{ .name = "change the mode of an own file that has no name any more", .want = .works, .do = struct {
        fn f(p: *const Place) usize {
            const fd = opened(p.made, .{ .ACCMODE = .WRONLY, .CREAT = true });
            if (!ok(fd)) return fd;
            _ = linux.unlink(p.made);
            return linux.fchmod(@intCast(fd), 0o600);
        }
    }.f },
    .{ .name = "change the mode of a source that is open for reading", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            const fd = opened(p.input, .{});
            return if (ok(fd)) linux.fchmod(@intCast(fd), 0o644) else 0;
        }
    }.f },
    .{ .name = "change the mode of the directory of sources", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            const fd = opened(p.source, .{ .DIRECTORY = true });
            return if (ok(fd)) linux.fchmod(@intCast(fd), 0o755) else 0;
        }
    }.f },
    .{ .name = "change the times of a source that is open for reading", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            const fd = opened(p.input, .{});
            return if (ok(fd)) touch(fd) else 0;
        }
    }.f },
    .{ .name = "give a source an owner through an open file", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            const fd = opened(p.input, .{});
            return if (ok(fd)) linux.syscall3(.fchown, fd, linux.geteuid(), linux.getegid()) else 0;
        }
    }.f },
    .{ .name = "mark a source that is open for reading", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            const fd = opened(p.input, .{});
            return if (ok(fd)) mark(fd, "user.blaze") else 0;
        }
    }.f },
    .{
        .name = "change the mode of an own file and of a source under one number, by turns",
        .want = .refused,
        .do = struct {
            fn f(p: *const Place) usize {
                const kept = opened(p.input, .{});
                const mine = opened(p.made, .{ .CREAT = true });
                defer _ = linux.unlink(p.made);
                const number = linux.dup(@intCast(mine));
                if (!ok(kept) or !ok(mine) or !ok(number)) return 0;
                // Another process that shares its files turns the number over all the time.
                const flags = linux.CLONE.FILES | @as(usize, @backingInt(linux.SIG.CHLD));
                const other = linux.syscall5(.clone, flags, 0, 0, 0, 0);
                if (other == 0) {
                    while (true) {
                        _ = linux.dup3(@intCast(kept), @intCast(number), 0);
                        _ = linux.dup3(@intCast(mine), @intCast(number), 0);
                    }
                }
                if (!ok(other)) return 0;
                defer {
                    var status: i32 = 0;
                    _ = linux.kill(@intCast(other), .KILL);
                    _ = linux.waitpid(@intCast(other), &status, 0);
                }
                for (0..2000) |_| {
                    _ = linux.fchmod(@intCast(number), 0o664);
                    if (modeOf(p.input) != 0o100644) {
                        _ = linux.fchmod(@intCast(kept), 0o644);
                        return 0;
                    }
                }
                return refusal(@backingInt(linux.E.PERM));
            }
        }.f,
    },
    .{
        .name = "let a ready file send a signal to a process of the machine",
        .want = .refused,
        .do = struct {
            fn f(p: *const Place) usize {
                const ends = worker.pipe() catch return 0;
                return linux.fcntl(ends[0], 8, @intCast(p.stranger)); // F_SETOWN
            }
        }.f,
    },
    .{ .name = "make an open file run with its owner's rights", .want = .refused, .do = struct {
        fn f(p: *const Place) usize {
            const fd = opened(p.made, .{ .ACCMODE = .WRONLY, .CREAT = true });
            defer _ = linux.unlink(p.made);
            return if (ok(fd)) linux.fchmod(@intCast(fd), 0o4755) else 0;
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
    .{ .name = "read a random device without tools", .want = .refused, .do = struct {
        fn f(_: *const Place) usize {
            return reads("/dev/urandom");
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

/// One act for the child of a worker.
const Try = struct {
    place: *const Place,
    act: *const fn (*const Place) usize,
    say: linux.fd_t,

    fn run(context: *const anyopaque) noreturn {
        const x: *const Try = @ptrCast(@alignCast(context));
        const result = x.act(x.place);
        _ = linux.write(x.say, @ptrCast(&result), @sizeOf(usize));
        linux.exit_group(0);
    }
};

/// In a process of its own, because a worker ends every child that it has. Without a job the act runs free.
fn attempt(
    a: mem.Allocator,
    p: *const Place,
    act: *const fn (*const Place) usize,
    job: ?worker.Job,
) !struct { status: worker.Status, result: ?usize } {
    const say = try worker.pipe();
    defer _ = linux.close(say[0]);
    const x: Try = .{ .place = p, .act = act, .say = say[1] };
    const pid = linux.fork();
    if (pid == 0) {
        _ = linux.close(say[0]);
        var j = job orelse {
            _ = linux.syscall0(.setsid);
            _ = linux.chdir(p.source);
            Try.run(&x);
        };
        j.copied = worker.resident() catch linux.exit_group(@backingInt(worker.Status.supervisor));
        j.start = .{ .call = .{ .context = &x, .run = Try.run } };
        const status = worker.run(a, j) catch |err| {
            debug.print("worker: {t}\n", .{err});
            linux.exit_group(@backingInt(worker.Status.supervisor));
        };
        linux.exit_group(@backingInt(status));
    }
    _ = linux.close(say[1]);
    if (!ok(pid)) return error.Fork;
    var status: i32 = 0;
    if (!ok(linux.waitpid(@intCast(pid), &status, 0))) return error.Wait;
    if (status & 0x7f != 0) return error.WorkerCrashed;
    var result: usize = undefined;
    const said = linux.read(say[0], @ptrCast(&result), @sizeOf(usize)) == @sizeOf(usize);
    return .{ .status = @fromBackingInt(@as(u8, @intCast(status >> 8 & 0xff))), .result = if (said) result else null };
}

/// How a run ends that passes a limit.
const Ends = struct { name: S, do: *const fn (*const Place) usize, status: worker.Status };
const endings = [_]Ends{
    .{ .name = "start too many processes", .status = .processes, .do = struct {
        fn f(_: *const Place) usize {
            for (0..64) |_| if (linux.fork() == 0) pause();
            pause();
        }
    }.f },
    .{ .name = "take too much memory", .status = .memory, .do = struct {
        fn f(_: *const Place) usize {
            const words = std.heap.page_allocator.alloc(u8, 256 << 20) catch return refusal(1);
            @memset(words, 1);
            mem.doNotOptimizeAway(words.ptr);
            pause();
        }
    }.f },
    .{ .name = "wait for ever", .status = .clock, .do = struct {
        fn f(_: *const Place) usize {
            pause();
        }
    }.f },
    .{ .name = "work for ever, in a child that left the session", .status = .processor, .do = struct {
        fn f(_: *const Place) usize {
            if (linux.fork() == 0 and linux.fork() == 0) {
                _ = linux.syscall0(.setsid);
                while (true) std.atomic.spinLoopHint();
            }
            pause();
        }
    }.f },
    .{ .name = "write a file that is too large", .status = .file_size, .do = struct {
        fn f(p: *const Place) usize {
            _ = writes(p.made);
            return linux.syscall2(.truncate, @intFromPtr(p.made), 8 << 20);
        }
    }.f },
    .{ .name = "leave a child behind", .status = .done, .do = struct {
        fn f(_: *const Place) usize {
            if (linux.fork() == 0) pause();
            return 0;
        }
    }.f },
};

fn pause() noreturn {
    while (true) _ = linux.nanosleep(&.{ .sec = 1000, .nsec = 0 }, null);
}

test "rust.host a confined process on Linux does what a script may and nothing else" {
    if (builtin.os.tag != .linux) return error.SkipZigTest;
    const t = std.testing;
    var system: linux.utsname = undefined;
    _ = linux.uname(&system);
    debug.print("kernel {s}, Landlock {d}\n", .{ mem.sliceTo(&system.release, 0), rules.version() });
    // A system without it runs no script. That is a refusal by name, and nothing to test here.
    if (!rules.supported()) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var temp = t.tmpDir(.{});
    defer temp.cleanup();
    for ([_]S{ "work", "work/source", "work/out", "other" }) |dir| try temp.dir.createDir(t.io, dir, .fromMode(0o755));
    for ([_]S{ "work/source/input", "other/secret", "other/loose" }) |file| {
        try temp.dir.writeFile(t.io, .{
            .sub_path = file,
            .data = "secret",
            .flags = .{ .permissions = .fromMode(0o644) },
        });
    }
    const top = try temp.dir.realPathFileAlloc(t.io, ".", a);
    const Path = struct {
        fn of(b: mem.Allocator, root: S, name: S) !Z {
            return (try std.fmt.allocPrintSentinel(b, "{s}/{s}", .{ root, name }, 0)).ptr;
        }
    };
    // The only program that the guest may start: the system's own `true`, as if the guest had compiled it.
    try std.Io.Dir.cwd().copyFile("/usr/bin/true", temp.dir, "work/out/ran", t.io, .{});

    const stranger = linux.fork();
    if (stranger == 0) pause();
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
    var job: worker.Job = .{
        .limits = .{
            .cpu = 2,
            .file = 4 << 20,
            .wall = 3 * std.time.ns_per_s,
            .all = 60 * std.time.ns_per_s,
            .memory = 64 << 20,
        },
        .grants = &grants,
        .known = &.{ mem.span(p.source), mem.span(p.out) },
        .cwd = mem.span(p.source),
        .forks = true,
        .start = undefined,
    };
    var failures: usize = 0;
    for (acts) |act| {
        const free = try attempt(a, &p, act.do, null);
        const bound = try attempt(a, &p, act.do, job);
        const before = free.result orelse {
            debug.print("WRONG {s}: gave no result when free, and ended with {t}\n", .{ act.name, free.status });
            failures += 1;
            continue;
        };
        const after = bound.result orelse {
            debug.print("WRONG {s}: the run ended with {t}, and shall end with done\n", .{ act.name, bound.status });
            failures += 1;
            continue;
        };
        const e = linux.errno(after);
        const good = bound.status == .done and switch (act.want) {
            .works => ok(after),
            .refused => ok(before) and refuses(e),
            .never => refuses(e),
        };
        if (act.want == .never) debug.print("{s}: {t} free\n", .{ act.name, linux.errno(before) });
        if (good) continue;
        failures += 1;
        debug.print("WRONG {s}: shall be {t}, is {t} free and {t} confined, and the run ended with {t}\n", .{
            act.name,
            act.want,
            linux.errno(before),
            e,
            bound.status,
        });
    }
    for (endings) |end| {
        const got = try attempt(a, &p, end.do, job);
        if (got.status == end.status) continue;
        failures += 1;
        debug.print("WRONG {s}: the run ended with {t}, and shall end with {t}\n", .{
            end.name,
            got.status,
            end.status,
        });
    }
    job.grants = &(grants ++ worker.random);
    const devices = try attempt(a, &p, struct {
        fn f(_: *const Place) usize {
            for ([_]Z{ "/dev/urandom", "/dev/random" }) |path| {
                const read = reads(path);
                if (!ok(read)) return read;
                if (!refuses(linux.errno(writes(path)))) return refusal(@backingInt(linux.E.INVAL));
            }
            return 0;
        }
    }.f, job);
    if (devices.result != 0) {
        failures += 1;
        debug.print(
            "WRONG read the random devices with tools, and never write them: gave {?d}, and the run ended with {t}\n",
            .{ devices.result, devices.status },
        );
    }
    // Only a guest with tools starts others.
    job.grants = &grants;
    job.forks = false;
    const alone = try attempt(a, &p, struct {
        fn f(_: *const Place) usize {
            const pid = linux.fork();
            if (pid == 0) linux.exit_group(0);
            return pid;
        }
    }.f, job);
    const e: ?linux.E = if (alone.result) |result| linux.errno(result) else null;
    if (e != .PERM) {
        failures += 1;
        debug.print("WRONG start a process without tools: shall be PERM, is {?t}, and the run ended with {t}\n", .{
            e,
            alone.status,
        });
    }
    // Exact process limit boundaries (counting the root guest as one process): higher limits allow parallel children
    // above 16 while still enforcing their own bound.
    const spawnMany = struct {
        fn concurrently(comptime count: usize) *const fn (*const Place) usize {
            return struct {
                fn f(_: *const Place) usize {
                    const ready = worker.pipe() catch return refusal(@backingInt(linux.E.MFILE));
                    const release = worker.pipe() catch return refusal(@backingInt(linux.E.MFILE));
                    var pids: [count]linux.pid_t = undefined;
                    for (&pids) |*slot| {
                        const pid = linux.fork();
                        if (pid == 0) {
                            _ = linux.close(ready[0]);
                            _ = linux.close(release[1]);
                            _ = linux.write(ready[1], "x", 1);
                            var byte: [1]u8 = undefined;
                            _ = linux.read(release[0], &byte, 1);
                            linux.exit_group(0);
                        }
                        if (!ok(pid)) return pid;
                        slot.* = @intCast(pid);
                    }
                    _ = linux.close(ready[1]);
                    _ = linux.close(release[0]);
                    var seen: usize = 0;
                    while (seen < count) {
                        var buf: [count]u8 = undefined;
                        const n = linux.read(ready[0], &buf, count - seen);
                        if (!ok(n) or n == 0) return refusal(@backingInt(linux.E.IO));
                        seen += n;
                    }
                    _ = linux.close(ready[0]);
                    _ = linux.close(release[1]);
                    for (pids) |pid| {
                        var status: i32 = 0;
                        if (!ok(linux.waitpid(pid, &status, 0)) or status != 0) {
                            return refusal(@backingInt(linux.E.CHILD));
                        }
                    }
                    return 0;
                }
            }.f;
        }
    };
    job.forks = true;
    const ProcessCase = struct { limit: u64, children: usize, do: *const fn (*const Place) usize, want: worker.Status };
    for ([_]ProcessCase{
        .{ .limit = 1, .children = 1, .do = spawnMany.concurrently(1), .want = .processes },
        .{ .limit = 16, .children = 15, .do = spawnMany.concurrently(15), .want = .done },
        .{ .limit = 16, .children = 16, .do = spawnMany.concurrently(16), .want = .processes },
        .{ .limit = 24, .children = 23, .do = spawnMany.concurrently(23), .want = .done },
        .{ .limit = 24, .children = 24, .do = spawnMany.concurrently(24), .want = .processes },
    }) |case| {
        job.limits.processes = case.limit;
        const got = try attempt(a, &p, case.do, job);
        if (got.status != case.want or (case.want == .done and got.result != 0)) {
            failures += 1;
            debug.print(
                "WRONG {d} concurrent children under limit {d}: gave {?d}, ended with {t}, shall end with {t}\n",
                .{ case.children, case.limit, got.result, got.status, case.want },
            );
        }
    }
    if (failures != 0) return error.ActsWentWrong;
}

fn refuses(e: linux.E) bool {
    return switch (e) {
        // The third is a link or a move across the border of what is granted.
        .PERM, .ACCES, .XDEV => true,
        else => false,
    };
}
