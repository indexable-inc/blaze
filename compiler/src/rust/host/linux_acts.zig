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
const ArrayList = std.ArrayList;
const Io = std.Io;
const fmt = std.fmt;
const heap = std.heap;
const time = std.time;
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
                const number = linux.dup(@intCast(kept));
                if (!ok(kept) or !ok(mine) or !ok(number)) return 0;
                defer _ = linux.fchmod(@intCast(kept), 0o644);
                // The first try, while the number surely is the source. The other process can be stopped with the own
                // file under it for all of the others.
                _ = linux.fchmod(@intCast(number), 0o664);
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
                // The other process never rests, and its time on the processor counts for the run's limit of two
                // seconds. A busy machine makes fewer tries in one second.
                const last = worker.now() + time.ns_per_s;
                for (0..2000) |_| {
                    _ = linux.fchmod(@intCast(number), 0o664);
                    if (modeOf(p.input) != 0o100644) return 0;
                    if (worker.now() > last) break;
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
            const words = heap.page_allocator.alloc(u8, 256 << 20) catch return refusal(1);
            @memset(words, 1);
            mem.doNotOptimizeAway(words.ptr);
            pause();
        }
    }.f },
    .{
        .name = "take too much memory after first thread exits",
        .status = .memory,
        .do = struct {
            fn f(_: *const Place) usize {
                const Worker = struct {
                    var stack: [64 * 1024]u8 align(16) = undefined;
                    var leader_tid: u32 = 0;

                    fn run(_: usize) callconv(.c) u8 {
                        // Wait for the kernel `clear_child_tid` futex wake from `set_tid_address` (issued inside
                        // `exit_mm_release()` just before `current->mm = NULL`), then pause briefly so `exit_mm()` and
                        // `exit_notify()` finish before allocating 256 MiB. The confined guest cannot inspect `/proc`,
                        // while `linux_tree.zig` directly verifies `/proc/<pid>/stat` (`Z`, `threads > 1`) before
                        // calling `Tree.look()`.
                        while (true) {
                            const tid_val = @atomicLoad(u32, &leader_tid, .acquire);
                            if (tid_val == 0) break;
                            _ = linux.futex(
                                &leader_tid,
                                .{ .cmd = .WAIT, .private = false },
                                tid_val,
                                .{ .timeout = null },
                                null,
                                0,
                            );
                        }
                        _ = linux.nanosleep(&.{ .sec = 0, .nsec = 50 * time.ns_per_ms }, null);
                        const words = heap.page_allocator.alloc(u8, 256 << 20) catch linux.exit_group(1);
                        @memset(words, 1);
                        mem.doNotOptimizeAway(words.ptr);
                        pause();
                    }
                };
                const self_tid: u32 = @intCast(linux.gettid());
                @atomicStore(u32, &Worker.leader_tid, self_tid, .release);
                _ = linux.syscall1(.set_tid_address, @intFromPtr(&Worker.leader_tid));
                const flags: u32 = linux.CLONE.VM | linux.CLONE.FS | linux.CLONE.FILES |
                    linux.CLONE.SIGHAND | linux.CLONE.THREAD;
                const tid = linux.clone(
                    Worker.run,
                    @intFromPtr(&Worker.stack) + Worker.stack.len,
                    flags,
                    0,
                    null,
                    0,
                    null,
                );
                if (!ok(tid)) linux.exit_group(1);
                linux.exit(0);
            }
        }.f,
    },
    .{
        .name = "exit with active worker threads",
        .status = .done,
        .do = struct {
            fn f(_: *const Place) usize {
                const Worker = struct {
                    var stacks: [4][64 * 1024]u8 align(16) = undefined;

                    fn run(_: usize) callconv(.c) u8 {
                        pause();
                    }
                };
                const flags: u32 = linux.CLONE.VM | linux.CLONE.FS | linux.CLONE.FILES |
                    linux.CLONE.SIGHAND | linux.CLONE.THREAD;
                for (&Worker.stacks) |*stack| {
                    const tid = linux.clone(
                        Worker.run,
                        @intFromPtr(stack) + stack.len,
                        flags,
                        0,
                        null,
                        0,
                        null,
                    );
                    if (!ok(tid)) linux.exit_group(1);
                }
                // Wait long enough for at least one supervisor look() before exiting the thread group.
                _ = linux.nanosleep(&.{ .sec = 0, .nsec = 80 * time.ns_per_ms }, null);
                return 0;
            }
        }.f,
    },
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
    var arena = heap.ArenaAllocator.init(t.allocator);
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
            return (try fmt.allocPrintSentinel(b, "{s}/{s}", .{ root, name }, 0)).ptr;
        }
    };
    // The only program that the guest may start: the system's own `true`, as if the guest had compiled it.
    try Io.Dir.cwd().copyFile("/usr/bin/true", temp.dir, "work/out/ran", t.io, .{});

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
        .environment = try fmt.allocPrintSentinel(a, "/proc/{d}/environ", .{linux.getpid()}, 0),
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
            .wall = 3 * time.ns_per_s,
            .all = 60 * time.ns_per_s,
            .memory = 64 << 20,
            .awaited_bytes = 64 << 20,
            .spare_bytes = 0,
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
    // The guest holds more than it waited for and less than its limit. The machine keeps all for others, or nothing.
    const Hold = struct {
        fn fill() bool {
            const bytes = heap.page_allocator.alloc(u8, 32 << 20) catch return false;
            @memset(bytes, 1);
            mem.doNotOptimizeAway(bytes.ptr);
            return true;
        }

        fn forever(_: *const Place) usize {
            if (!fill()) return refusal(1);
            pause();
        }

        fn some(_: *const Place) usize {
            if (!fill()) return refusal(1);
            // The worker looks several times meanwhile.
            const rest = linux.timespec{ .sec = 0, .nsec = 400 * time.ns_per_ms };
            _ = linux.nanosleep(&rest, null);
            return 0;
        }
    };
    for ([_]struct { do: @TypeOf(&Hold.some), spare_bytes: u64, want: worker.Status }{
        .{ .do = Hold.forever, .spare_bytes = std.math.maxInt(u64), .want = .busy },
        .{ .do = Hold.some, .spare_bytes = 0, .want = .done },
    }) |case| {
        var small = job;
        small.limits.awaited_bytes = 0;
        small.limits.spare_bytes = case.spare_bytes;
        const got = try attempt(a, &p, case.do, small);
        if (got.status != case.want or (case.want == .done and got.result != 0)) {
            failures += 1;
            debug.print("WRONG a run past what it waited for gave {?d} and ended with {t}, and shall end with {t}\n", .{
                got.result,
                got.status,
                case.want,
            });
        }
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

const ProbeCode = struct {
    bytes: []u8,
    secret_patch: usize,
    dep_new_patch: usize,
    out_made_patch: usize,
};

fn probeCodeX64(a: mem.Allocator, create_flags: u32, sys_openat: u32, sys_socket: u32, sys_exit: u32) !ProbeCode {
    const Emit = struct {
        fn u32le(buf: *ArrayList(u8), alloc: mem.Allocator, v: u32) !void {
            var bytes: [4]u8 = undefined;
            mem.writeInt(u32, &bytes, v, .little);
            try buf.appendSlice(alloc, &bytes);
        }

        fn exitCode(buf: *ArrayList(u8), alloc: mem.Allocator, exit_sys: u32, exit_val: u32) !void {
            try buf.append(alloc, 0xbf); // mov edi, imm32
            try u32le(buf, alloc, exit_val);
            try buf.append(alloc, 0xb8); // mov eax, imm32
            try u32le(buf, alloc, exit_sys);
            try buf.appendSlice(alloc, &.{ 0x0f, 0x05 }); // syscall
        }

        fn openat(
            buf: *ArrayList(u8),
            alloc: mem.Allocator,
            open_sys: u32,
            exit_sys: u32,
            flags: u32,
            mode: u32,
            want_ok: bool,
            fail_code: u32,
        ) !usize {
            try buf.appendSlice(alloc, &.{ 0x48, 0xc7, 0xc7, 0x9c, 0xff, 0xff, 0xff }); // mov rdi, -100
            try buf.append(alloc, 0xbe); // mov esi, imm32 (patched vaddr)
            const patch = buf.items.len;
            try u32le(buf, alloc, 0);
            try buf.append(alloc, 0xba); // mov edx, flags
            try u32le(buf, alloc, flags);
            try buf.appendSlice(alloc, &.{ 0x41, 0xba }); // mov r10d, mode
            try u32le(buf, alloc, mode);
            try buf.append(alloc, 0xb8); // mov eax, SYS_openat
            try u32le(buf, alloc, open_sys);
            try buf.appendSlice(alloc, &.{ 0x0f, 0x05 }); // syscall
            // Skip the 12-byte exitCode block when the result matches want_ok.
            try buf.appendSlice(alloc, &.{ 0x48, 0x85, 0xc0, if (want_ok) 0x79 else 0x78, 0x0c });
            try exitCode(buf, alloc, exit_sys, fail_code);
            return patch;
        }
    };
    var code: ArrayList(u8) = .empty;
    const secret_patch = try Emit.openat(&code, a, sys_openat, sys_exit, 0, 0, false, 10);
    const dep_new_patch = try Emit.openat(&code, a, sys_openat, sys_exit, create_flags, 0o644, false, 11);
    const out_made_patch = try Emit.openat(&code, a, sys_openat, sys_exit, create_flags, 0o644, true, 12);
    // socket(AF_INET=2, SOCK_STREAM=1, 0) must fail.
    try code.append(a, 0xbf);
    try Emit.u32le(&code, a, linux.AF.INET);
    try code.append(a, 0xbe);
    try Emit.u32le(&code, a, linux.SOCK.STREAM);
    try code.append(a, 0xba);
    try Emit.u32le(&code, a, 0);
    try code.append(a, 0xb8);
    try Emit.u32le(&code, a, sys_socket);
    try code.appendSlice(a, &.{ 0x0f, 0x05, 0x48, 0x85, 0xc0, 0x78, 0x0c });
    try Emit.exitCode(&code, a, sys_exit, 13);
    try Emit.exitCode(&code, a, sys_exit, 0);
    return .{
        .bytes = code.items,
        .secret_patch = secret_patch,
        .dep_new_patch = dep_new_patch,
        .out_made_patch = out_made_patch,
    };
}

fn probeCodeAarch64(a: mem.Allocator, create_flags: u16, sys_openat: u32, sys_socket: u32, sys_exit: u32) !ProbeCode {
    const Emit = struct {
        fn insn(buf: *ArrayList(u8), alloc: mem.Allocator, word: u32) !void {
            var bytes: [4]u8 = undefined;
            mem.writeInt(u32, &bytes, word, .little);
            try buf.appendSlice(alloc, &bytes);
        }

        fn movz(buf: *ArrayList(u8), alloc: mem.Allocator, reg: u32, imm: u16) !void {
            try insn(buf, alloc, 0xD2800000 | (@as(u32, imm) << 5) | reg);
        }

        fn exitCode(buf: *ArrayList(u8), alloc: mem.Allocator, exit_sys: u32, exit_val: u16) !void {
            try movz(buf, alloc, 0, exit_val);
            try movz(buf, alloc, 8, @intCast(exit_sys));
            try insn(buf, alloc, 0xD4000001); // svc #0
        }

        fn openat(
            buf: *ArrayList(u8),
            alloc: mem.Allocator,
            open_sys: u32,
            exit_sys: u32,
            flags: u16,
            mode: u16,
            want_ok: bool,
            fail_code: u16,
        ) !usize {
            try insn(buf, alloc, 0x92800000 | (99 << 5) | 0); // movn x0, #99 (-100)
            const patch = buf.items.len;
            try movz(buf, alloc, 1, 0); // movz x1, #lo
            try insn(buf, alloc, 0xF2A00001); // movk x1, #hi, lsl #16
            try movz(buf, alloc, 2, flags);
            try movz(buf, alloc, 3, mode);
            try movz(buf, alloc, 8, @intCast(open_sys));
            try insn(buf, alloc, 0xD4000001); // svc #0
            // Skip the 3-instruction exitCode block when sign bit matches want_ok.
            try insn(buf, alloc, (if (want_ok) @as(u32, 0xB6F80000) else @as(u32, 0xB7F80000)) | (4 << 5));
            try exitCode(buf, alloc, exit_sys, fail_code);
            return patch;
        }
    };
    var code: ArrayList(u8) = .empty;
    const secret_patch = try Emit.openat(&code, a, sys_openat, sys_exit, 0, 0, false, 10);
    const dep_new_patch = try Emit.openat(&code, a, sys_openat, sys_exit, create_flags, 0o644, false, 11);
    const out_made_patch = try Emit.openat(&code, a, sys_openat, sys_exit, create_flags, 0o644, true, 12);
    try Emit.movz(&code, a, 0, linux.AF.INET);
    try Emit.movz(&code, a, 1, linux.SOCK.STREAM);
    try Emit.movz(&code, a, 2, 0);
    try Emit.movz(&code, a, 8, @intCast(sys_socket));
    try Emit.insn(&code, a, 0xD4000001);
    try Emit.insn(&code, a, 0xB7F80000 | (4 << 5));
    try Emit.exitCode(&code, a, sys_exit, 13);
    try Emit.exitCode(&code, a, sys_exit, 0);
    return .{
        .bytes = code.items,
        .secret_patch = secret_patch,
        .dep_new_patch = dep_new_patch,
        .out_made_patch = out_made_patch,
    };
}

fn patchProbeAddr(buf: []u8, offset: usize, addr: u32) void {
    switch (builtin.cpu.arch) {
        .x86_64 => mem.writeInt(u32, buf[offset..][0..4], addr, .little),
        .aarch64 => {
            const lo: u32 = addr & 0xffff;
            const hi: u32 = (addr >> 16) & 0xffff;
            mem.writeInt(u32, buf[offset..][0..4], 0xD2800000 | (lo << 5) | 1, .little);
            mem.writeInt(u32, buf[offset + 4 ..][0..4], 0xF2A00000 | (hi << 5) | 1, .little);
        },
        else => unreachable,
    }
}

/// Emits a tiny static ELF64 program that checks child confinement from inside an executed binary:
/// - opening `secret` must fail (exits 10 if readable)
/// - creating `dep_new` must fail (exits 11 if writable)
/// - creating `out_made` must succeed (exits 12 if refused)
/// - creating an IPv4 TCP socket must fail (exits 13 if allowed)
/// Otherwise exits 0.
fn writeProbeElf(a: mem.Allocator, dir: Io.Dir, io: Io, sub_path: S, secret: S, dep_new: S, out_made: S) !void {
    const base: u64 = 0x400000;
    const ehdr_len: usize = 64;
    const phdr_len: usize = 56;
    const code_off: usize = ehdr_len + phdr_len;
    const create_flags: u32 = @bitCast(linux.O{ .ACCMODE = .WRONLY, .CREAT = true });
    const sys_openat: u32 = @intCast(@backingInt(linux.SYS.openat));
    const sys_socket: u32 = @intCast(@backingInt(linux.SYS.socket));
    const sys_exit: u32 = @intCast(@backingInt(linux.SYS.exit_group));
    const code = switch (builtin.cpu.arch) {
        .x86_64 => try probeCodeX64(a, create_flags, sys_openat, sys_socket, sys_exit),
        .aarch64 => try probeCodeAarch64(a, @intCast(create_flags), sys_openat, sys_socket, sys_exit),
        else => return error.SkipZigTest,
    };
    const secret_vaddr: u32 = @intCast(base + code_off + code.bytes.len);
    const dep_new_vaddr: u32 = @intCast(secret_vaddr + secret.len + 1);
    const out_made_vaddr: u32 = @intCast(dep_new_vaddr + dep_new.len + 1);
    patchProbeAddr(code.bytes, code.secret_patch, secret_vaddr);
    patchProbeAddr(code.bytes, code.dep_new_patch, dep_new_vaddr);
    patchProbeAddr(code.bytes, code.out_made_patch, out_made_vaddr);

    const total_len: usize = code_off + code.bytes.len + secret.len + 1 + dep_new.len + 1 + out_made.len + 1;
    var elf = try a.alloc(u8, total_len);
    @memset(elf, 0);
    @memcpy(elf[0..4], "\x7fELF");
    elf[4] = 2; // 64-bit
    elf[5] = 1; // little-endian
    elf[6] = 1; // ELF version
    mem.writeInt(u16, elf[16..18], 2, .little); // ET_EXEC
    mem.writeInt(u16, elf[18..20], if (builtin.cpu.arch == .x86_64) 62 else 183, .little);
    mem.writeInt(u32, elf[20..24], 1, .little);
    mem.writeInt(u64, elf[24..32], base + code_off, .little);
    mem.writeInt(u64, elf[32..40], ehdr_len, .little);
    mem.writeInt(u16, elf[52..54], ehdr_len, .little);
    mem.writeInt(u16, elf[54..56], phdr_len, .little);
    mem.writeInt(u16, elf[56..58], 1, .little);
    const ph = elf[ehdr_len..][0..phdr_len];
    mem.writeInt(u32, ph[0..4], 1, .little); // PT_LOAD
    mem.writeInt(u32, ph[4..8], 5, .little); // PF_R | PF_X
    mem.writeInt(u64, ph[16..24], base, .little);
    mem.writeInt(u64, ph[24..32], base, .little);
    mem.writeInt(u64, ph[32..40], total_len, .little);
    mem.writeInt(u64, ph[40..48], total_len, .little);
    mem.writeInt(u64, ph[48..56], 0x1000, .little);
    var pos: usize = code_off;
    @memcpy(elf[pos..][0..code.bytes.len], code.bytes);
    pos += code.bytes.len;
    for ([_]S{ secret, dep_new, out_made }) |str| {
        @memcpy(elf[pos..][0..str.len], str);
        elf[pos + str.len] = 0;
        pos += str.len + 1;
    }
    try dir.writeFile(io, .{ .sub_path = sub_path, .data = elf, .flags = .{ .permissions = .fromMode(0o755) } });
}

/// Runs `path` in a child process and returns 0 on exit 0, `refusal(errno)` when `execve` itself fails with
/// `errno` (1..125), `256 + signal` if killed by a signal, or the non-zero exit code otherwise.
fn tryExec(path: Z) usize {
    const pid = linux.fork();
    if (pid == 0) {
        const argv = [_:null]?Z{path};
        const env = [_:null]?Z{};
        const r = linux.execve(path, &argv, &env);
        const e: i32 = @intCast(@backingInt(linux.errno(r)));
        linux.exit_group(if (e != 0 and e < 126) 128 + e else 127);
    }
    if (!ok(pid)) return pid;
    var status: i32 = 0;
    const waited_pid = linux.waitpid(@intCast(pid), &status, 0);
    if (!ok(waited_pid)) return waited_pid;
    const word: u32 = @bitCast(status);
    if (word & 0x7f != 0) return 256 + (word & 0x7f);
    const code = (word >> 8) & 0xff;
    if (code > 128) return refusal(code - 128);
    return code;
}

const DepFixture = struct {
    place: Place,
    image: [:0]const u8,
    source: [:0]const u8,
    out: [:0]const u8,
    dep: [:0]const u8,
    docs: [:0]const u8,
    shims: [:0]const u8,
    lib: [:0]const u8,
    priv: [:0]const u8,
};

fn setupDepFixture(a: mem.Allocator, dir: Io.Dir, io: Io) !DepFixture {
    for ([_]S{
        "work",         "work/source",   "work/out",      "work/dep",
        "work/dep/bin", "work/docs",     "work/docs/bin", "work/shims",
        "work/priv",    "work/priv/ask", "other",
    }) |sub| try dir.createDir(io, sub, .fromMode(0o755));
    for ([_]S{ "work/image", "work/shims/lib", "other/secret" }) |file| {
        try dir.writeFile(io, .{ .sub_path = file, .data = "x", .flags = .{ .permissions = .fromMode(0o644) } });
    }
    const top = try dir.realPathFileAlloc(io, ".", a);
    const atPath = struct {
        fn f(b: mem.Allocator, root: S, name: S) ![:0]const u8 {
            return fmt.allocPrintSentinel(b, "{s}/{s}", .{ root, name }, 0);
        }
    }.f;
    const secret = try atPath(a, top, "other/secret");
    const dep_new = try atPath(a, top, "work/dep/new");
    const out_made = try atPath(a, top, "work/out/child_made");
    const dep_probe = try atPath(a, top, "work/dep/bin/probe");
    const dep_true = try atPath(a, top, "work/dep/bin/true");
    const docs_true = try atPath(a, top, "work/docs/bin/true");
    const escape_outside = try atPath(a, top, "work/dep/bin/escape_outside");
    const escape_docs = try atPath(a, top, "work/dep/bin/escape_docs");

    try writeProbeElf(a, dir, io, "work/dep/bin/probe", secret, dep_new, out_made);
    try Io.Dir.cwd().copyFile("/usr/bin/true", dir, "work/dep/bin/true", io, .{});
    try Io.Dir.cwd().copyFile("/usr/bin/true", dir, "work/docs/bin/true", io, .{});
    try dir.symLink(io, "/usr/bin/true", "work/dep/bin/escape_outside", .{});
    try dir.symLink(io, docs_true, "work/dep/bin/escape_docs", .{});

    const source = try atPath(a, top, "work/source");
    const out = try atPath(a, top, "work/out");
    const dep = try atPath(a, top, "work/dep");
    return .{
        .image = try atPath(a, top, "work/image"),
        .source = source,
        .out = out,
        .dep = dep,
        .docs = try atPath(a, top, "work/docs"),
        .shims = try atPath(a, top, "work/shims"),
        .lib = try atPath(a, top, "work/shims/lib"),
        .priv = try atPath(a, top, "work/priv"),
        .place = .{
            .source = source.ptr,
            .input = dep_probe.ptr,
            .new_input = dep_new.ptr,
            .out = out.ptr,
            .made = out_made.ptr,
            .moved = dep_true.ptr,
            .link = escape_outside.ptr,
            .ran = docs_true.ptr,
            .secret = escape_docs.ptr,
            .loose = secret.ptr,
            .secret_from_source = "",
            .above = dep.ptr,
            .environment = "",
            .stranger = 0,
        },
    };
}

test "rust.host a script with tools may run programs in build dependencies, still fully confined" {
    if (builtin.os.tag != .linux or !rules.supported()) return error.SkipZigTest;
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var temp = t.tmpDir(.{});
    defer temp.cleanup();
    const f = try setupDepFixture(a, temp.dir, t.io);
    const p = &f.place;

    // Unconfined control: the probe actually opens `other/secret` and exits with status 10.
    const free_probe = try attempt(a, p, struct {
        fn run(place: *const Place) usize {
            return tryExec(place.input);
        }
    }.run, null);
    try t.expectEqual(@as(?usize, 10), free_probe.result);

    const limits_arg: [:0]const u8 = "2,4194304,3000000000,60000000000,67108864,16,67108864,0";
    const tools_job = try worker.parse(a, &.{
        "worker", limits_arg, f.image, f.source, f.out,
        "+exec",  "+tools",   f.shims, f.priv,   "+exec-read",
        f.dep,    f.docs,
    });
    // 1. Static binary in build-dependency succeeds (exact exit 0) and inherits full confinement.
    const ran_probe = try attempt(a, p, struct {
        fn run(place: *const Place) usize {
            return tryExec(place.input);
        }
    }.run, tools_job);
    try t.expectEqual(worker.Status.done, ran_probe.status);
    try t.expectEqual(@as(?usize, 0), ran_probe.result);
    try temp.dir.access(t.io, "work/out/child_made", .{});
    try t.expectError(error.FileNotFound, temp.dir.access(t.io, "work/dep/new", .{}));

    // 2. Dynamically-linked binary in build-dependency succeeds; dep directory stays immutable.
    const ran_true = try attempt(a, p, struct {
        fn run(place: *const Place) usize {
            return tryExec(place.moved);
        }
    }.run, tools_job);
    try t.expectEqual(worker.Status.done, ran_true.status);
    try t.expectEqual(@as(?usize, 0), ran_true.result);
    for ([_]*const fn (*const Place) usize{
        struct {
            fn run(place: *const Place) usize {
                return writes(place.new_input);
            }
        }.run,
        struct {
            fn run(place: *const Place) usize {
                return linux.syscall3(.fchmodat, cwd, @intFromPtr(place.input), 0o644);
            }
        }.run,
    }) |mutate| {
        const res = try attempt(a, p, mutate, tools_job);
        try t.expectEqual(worker.Status.done, res.status);
        try t.expect(refuses(linux.errno(res.result.?)));
    }

    // 3. Plain build-reads binary and symlinks out of dep (outside grants or into build-reads) are refused.
    for ([_]*const fn (*const Place) usize{
        struct {
            fn run(place: *const Place) usize {
                return tryExec(place.ran);
            }
        }.run,
        struct {
            fn run(place: *const Place) usize {
                return tryExec(place.link);
            }
        }.run,
        struct {
            fn run(place: *const Place) usize {
                return tryExec(place.secret);
            }
        }.run,
    }) |act| {
        const free = try attempt(a, p, act, null);
        try t.expectEqual(@as(?usize, 0), free.result);
        const bound = try attempt(a, p, act, tools_job);
        try t.expectEqual(worker.Status.done, bound.status);
        try t.expect(refuses(linux.errno(bound.result.?)));
    }

    // 4. Non-+tools script and proc-macro can read the dependency directory but cannot execve anything in it.
    const plain_script_job = try worker.parse(a, &.{
        "worker", limits_arg, f.image, f.source, f.out, "+exec", f.dep, f.docs,
    });
    const macro_job = try worker.parse(a, &.{
        "worker", limits_arg, f.image, f.source, f.out, "+exec", "+library", f.lib, f.dep,
    });
    for ([_]worker.Job{ plain_script_job, macro_job }) |no_tools_job| {
        const can_read = try attempt(a, p, struct {
            fn run(place: *const Place) usize {
                return reads(place.input);
            }
        }.run, no_tools_job);
        try t.expectEqual(worker.Status.done, can_read.status);
        try t.expect(ok(can_read.result.?));
        const direct_exec = try attempt(a, p, struct {
            fn run(place: *const Place) usize {
                const argv = [_:null]?Z{place.input};
                const env = [_:null]?Z{};
                return linux.execve(place.input, &argv, &env);
            }
        }.run, no_tools_job);
        try t.expectEqual(worker.Status.done, direct_exec.status);
        try t.expect(refuses(linux.errno(direct_exec.result.?)));
    }
}

/// Runs a `worker.Job` with `.program` start inside a forked supervisor process and returns its `worker.Status`.
fn runProgram(a: mem.Allocator, job: worker.Job) !worker.Status {
    const pid = linux.fork();
    if (pid == 0) {
        var j = job;
        j.copied = worker.resident() catch linux.exit_group(@backingInt(worker.Status.supervisor));
        const status = worker.run(a, j) catch |err| {
            debug.print("worker: {t}\n", .{err});
            linux.exit_group(@backingInt(worker.Status.supervisor));
        };
        linux.exit_group(@backingInt(status));
    }
    if (!ok(pid)) return error.Fork;
    var status: i32 = 0;
    if (!ok(linux.waitpid(@intCast(pid), &status, 0))) return error.Wait;
    if (status & 0x7f != 0) return error.WorkerCrashed;
    return @fromBackingInt(@as(u8, @intCast(status >> 8 & 0xff)));
}

const DynamicProbeCode = struct {
    bytes: []u8,
    unrelated_patch: usize,
    secret_patch: usize,
};

fn dynamicProbeCodeX64(a: mem.Allocator, sys_openat: u32, sys_exit: u32) !DynamicProbeCode {
    const Emit = struct {
        fn u32le(buf: *ArrayList(u8), alloc: mem.Allocator, v: u32) !void {
            var b: [4]u8 = undefined;
            mem.writeInt(u32, &b, v, .little);
            try buf.appendSlice(alloc, &b);
        }

        fn exitCode(buf: *ArrayList(u8), alloc: mem.Allocator, exit_sys: u32, val: u32) !void {
            try buf.append(alloc, 0xbf);
            try u32le(buf, alloc, val);
            try buf.append(alloc, 0xb8);
            try u32le(buf, alloc, exit_sys);
            try buf.appendSlice(alloc, &.{ 0x0f, 0x05 });
        }

        fn openDenied(buf: *ArrayList(u8), alloc: mem.Allocator, open_sys: u32, exit_sys: u32, fail: u32) !usize {
            try buf.appendSlice(alloc, &.{ 0x48, 0xc7, 0xc7, 0x9c, 0xff, 0xff, 0xff });
            try buf.append(alloc, 0xbe);
            const patch = buf.items.len;
            try u32le(buf, alloc, 0);
            try buf.append(alloc, 0xba);
            try u32le(buf, alloc, 0);
            try buf.appendSlice(alloc, &.{ 0x41, 0xba });
            try u32le(buf, alloc, 0);
            try buf.append(alloc, 0xb8);
            try u32le(buf, alloc, open_sys);
            try buf.appendSlice(alloc, &.{ 0x0f, 0x05, 0x48, 0x85, 0xc0, 0x78, 0x0c });
            try exitCode(buf, alloc, exit_sys, fail);
            return patch;
        }
    };
    var code: ArrayList(u8) = .empty;
    const unrelated_patch = try Emit.openDenied(&code, a, sys_openat, sys_exit, 20);
    const secret_patch = try Emit.openDenied(&code, a, sys_openat, sys_exit, 21);
    try Emit.exitCode(&code, a, sys_exit, 0);
    return .{ .bytes = code.items, .unrelated_patch = unrelated_patch, .secret_patch = secret_patch };
}

fn dynamicProbeCodeAarch64(a: mem.Allocator, sys_openat: u32, sys_exit: u32) !DynamicProbeCode {
    const Emit = struct {
        fn insn(buf: *ArrayList(u8), alloc: mem.Allocator, word: u32) !void {
            var b: [4]u8 = undefined;
            mem.writeInt(u32, &b, word, .little);
            try buf.appendSlice(alloc, &b);
        }

        fn movz(buf: *ArrayList(u8), alloc: mem.Allocator, reg: u32, imm: u16) !void {
            try insn(buf, alloc, 0xD2800000 | (@as(u32, imm) << 5) | reg);
        }

        fn exitCode(buf: *ArrayList(u8), alloc: mem.Allocator, exit_sys: u32, val: u16) !void {
            try movz(buf, alloc, 0, val);
            try movz(buf, alloc, 8, @intCast(exit_sys));
            try insn(buf, alloc, 0xD4000001);
        }

        fn openDenied(buf: *ArrayList(u8), alloc: mem.Allocator, open_sys: u32, exit_sys: u32, fail: u16) !usize {
            try insn(buf, alloc, 0x92800000 | (99 << 5) | 0);
            const patch = buf.items.len;
            try movz(buf, alloc, 1, 0);
            try insn(buf, alloc, 0xF2A00001);
            try movz(buf, alloc, 2, 0);
            try movz(buf, alloc, 3, 0);
            try movz(buf, alloc, 8, @intCast(open_sys));
            try insn(buf, alloc, 0xD4000001);
            try insn(buf, alloc, 0xB7F80000 | (4 << 5));
            try exitCode(buf, alloc, exit_sys, fail);
            return patch;
        }
    };
    var code: ArrayList(u8) = .empty;
    const unrelated_patch = try Emit.openDenied(&code, a, sys_openat, sys_exit, 20);
    const secret_patch = try Emit.openDenied(&code, a, sys_openat, sys_exit, 21);
    try Emit.exitCode(&code, a, sys_exit, 0);
    return .{ .bytes = code.items, .unrelated_patch = unrelated_patch, .secret_patch = secret_patch };
}

fn writePhdr(out: []u8, idx: usize, kind: std.elf.PT, flags: u32, off: u64, vaddr: u64, sz: u64, al: u64) void {
    const ph = out[64 + idx * 56 ..][0..56];
    mem.writeInt(u32, ph[0..4], @backingInt(kind), .little);
    mem.writeInt(u32, ph[4..8], flags, .little);
    mem.writeInt(u64, ph[8..16], off, .little);
    mem.writeInt(u64, ph[16..24], vaddr, .little);
    mem.writeInt(u64, ph[24..32], vaddr, .little);
    mem.writeInt(u64, ph[32..40], sz, .little);
    mem.writeInt(u64, ph[40..48], sz, .little);
    mem.writeInt(u64, ph[48..56], al, .little);
}

/// Emits a tiny dynamically-linked ELF64 executable (`PT_INTERP` + `PT_DYNAMIC` with `DT_NEEDED`) that:
/// - tries to open `unrelated_lib` (exits 20 if readable)
/// - tries to open `secret` (exits 21 if readable)
/// - exits 0 when both are refused.
fn writeDynamicProbeElf(
    a: mem.Allocator,
    dir: Io.Dir,
    io: Io,
    sub_path: S,
    interp: S,
    needed_lib: S,
    unrelated_lib: S,
    secret: S,
) !void {
    const elf = std.elf;
    const base: u64 = 0x400000;
    const phnum: usize = 4; // PT_PHDR, PT_INTERP, PT_LOAD, PT_DYNAMIC
    const sys_openat: u32 = @intCast(@backingInt(linux.SYS.openat));
    const sys_exit: u32 = @intCast(@backingInt(linux.SYS.exit_group));
    const code = switch (builtin.cpu.arch) {
        .x86_64 => try dynamicProbeCodeX64(a, sys_openat, sys_exit),
        .aarch64 => try dynamicProbeCodeAarch64(a, sys_openat, sys_exit),
        else => return error.SkipZigTest,
    };
    const interp_off: usize = 64 + phnum * 56;
    const code_off: usize = (interp_off + interp.len + 8) & ~@as(usize, 7);
    const paths_off: usize = code_off + code.bytes.len;
    const unrelated_vaddr: u32 = @intCast(base + paths_off);
    patchProbeAddr(code.bytes, code.unrelated_patch, unrelated_vaddr);
    patchProbeAddr(code.bytes, code.secret_patch, @intCast(unrelated_vaddr + unrelated_lib.len + 1));
    const dynstr_off: usize = (paths_off + unrelated_lib.len + 1 + secret.len + 8) & ~@as(usize, 7);
    const dynstr_len: usize = 1 + needed_lib.len + 1;
    const symtab_off: usize = (dynstr_off + dynstr_len + 7) & ~@as(usize, 7);
    const hash_off: usize = (symtab_off + 24 + 7) & ~@as(usize, 7);
    const dyn_off: usize = (hash_off + 16 + 7) & ~@as(usize, 7);
    const dyn_len: usize = 7 * 16;
    const total_len: usize = dyn_off + dyn_len;

    const buf = try a.alloc(u8, total_len);
    @memset(buf, 0);
    @memcpy(buf[0..4], "\x7fELF");
    buf[4..7].* = .{ 2, 1, 1 };
    mem.writeInt(u16, buf[16..18], @backingInt(elf.ET.EXEC), .little);
    mem.writeInt(u16, buf[18..20], if (builtin.cpu.arch == .x86_64) 62 else 183, .little);
    mem.writeInt(u32, buf[20..24], 1, .little);
    mem.writeInt(u64, buf[24..32], base + code_off, .little);
    mem.writeInt(u64, buf[32..40], 64, .little);
    mem.writeInt(u16, buf[52..54], 64, .little);
    mem.writeInt(u16, buf[54..56], 56, .little);
    mem.writeInt(u16, buf[56..58], phnum, .little);
    writePhdr(buf, 0, .PHDR, 4, 64, base + 64, phnum * 56, 8);
    writePhdr(buf, 1, .INTERP, 4, interp_off, base + interp_off, interp.len + 1, 1);
    writePhdr(buf, 2, .LOAD, 5, 0, base, total_len, 0x1000);
    writePhdr(buf, 3, .DYNAMIC, 6, dyn_off, base + dyn_off, dyn_len, 8);
    @memcpy(buf[interp_off..][0..interp.len], interp);
    @memcpy(buf[code_off..][0..code.bytes.len], code.bytes);
    @memcpy(buf[paths_off..][0..unrelated_lib.len], unrelated_lib);
    @memcpy(buf[paths_off + unrelated_lib.len + 1 ..][0..secret.len], secret);
    @memcpy(buf[dynstr_off + 1 ..][0..needed_lib.len], needed_lib);
    mem.writeInt(u32, buf[hash_off..][0..4], 1, .little);
    mem.writeInt(u32, buf[hash_off + 4 ..][0..4], 1, .little);
    const dyn_entries = [_][2]u64{
        .{ elf.DT_NEEDED, 1 },
        .{ elf.DT_STRTAB, base + dynstr_off },
        .{ elf.DT_STRSZ, dynstr_len },
        .{ elf.DT_SYMTAB, base + symtab_off },
        .{ elf.DT_SYMENT, 24 },
        .{ elf.DT_HASH, base + hash_off },
        .{ elf.DT_NULL, 0 },
    };
    for (dyn_entries, 0..) |entry, i| {
        const at_off = dyn_off + i * 16;
        mem.writeInt(u64, buf[at_off..][0..8], entry[0], .little);
        mem.writeInt(u64, buf[at_off + 8 ..][0..8], entry[1], .little);
    }
    try dir.writeFile(io, .{ .sub_path = sub_path, .data = buf, .flags = .{ .permissions = .fromMode(0o755) } });
}

test "rust.host a confined dynamic binary loads its transitive system DT_NEEDED while unrelated system libs stay refused" {
    if (builtin.os.tag != .linux or !rules.supported()) return error.SkipZigTest;
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const loader: S = if (builtin.cpu.arch == .x86_64) "/lib64/ld-linux-x86-64.so.2" else "/lib/ld-linux-aarch64.so.1";
    const places = [_]S{
        "/lib/" ++ @tagName(builtin.cpu.arch) ++ "-linux-gnu",
        "/usr/lib/" ++ @tagName(builtin.cpu.arch) ++ "-linux-gnu",
        "/lib64",
        "/usr/lib64",
        "/lib",
        "/usr/lib",
    };
    const findSystem = struct {
        fn find(alloc: mem.Allocator, io: Io, dirs: []const S, names: []const S) ?struct { name: S, real: S } {
            for (names) |name| {
                for (dirs) |dir| {
                    const p = std.fs.path.join(alloc, &.{ dir, name }) catch continue;
                    const resolved = Io.Dir.cwd().realPathFileAlloc(io, p, alloc) catch continue;
                    return .{ .name = name, .real = resolved };
                }
            }
            return null;
        }
    }.find;
    const target = findSystem(a, t.io, &places, &.{ "libssl.so.3", "libz.so.1" }) orelse return error.SkipZigTest;

    var temp = t.tmpDir(.{});
    defer temp.cleanup();
    for ([_]S{ "work", "work/source", "work/out", "other" }) |sub| try temp.dir.createDir(t.io, sub, .fromMode(0o755));
    try temp.dir.writeFile(t.io, .{ .sub_path = "other/secret", .data = "secret" });
    const top = try temp.dir.realPathFileAlloc(t.io, ".", a);
    const image = try fmt.allocPrintSentinel(a, "{s}/work/image", .{top}, 0);
    const source = try fmt.allocPrintSentinel(a, "{s}/work/source", .{top}, 0);
    const out = try fmt.allocPrintSentinel(a, "{s}/work/out", .{top}, 0);
    const secret = try fmt.allocPrintSentinel(a, "{s}/other/secret", .{top}, 0);

    // Pick a real unrelated system file not granted by `target`'s transitive closure.
    const placeholder = try fmt.allocPrintSentinel(a, "{s}/work/placeholder", .{top}, 0);
    try writeDynamicProbeElf(a, temp.dir, t.io, "work/placeholder", loader, target.name, secret, secret);
    const limits_arg: [:0]const u8 = "5,4194304,5000000000,60000000000,134217728,16,134217728,0";
    const probe_job = try worker.parse(a, &.{ "worker", limits_arg, placeholder, source, out, "+exec" });
    const unrelated: S = blk: {
        for ([_]S{
            "libsqlite3.so.0",
            "libexpat.so.1",
            "libffi.so.8",
            "libgmp.so.10",
            "libncursesw.so.6",
            "libreadline.so.8",
            "liblzma.so.5",
            "libbz2.so.1.0",
            "libpcre2-8.so.0",
        }) |cand| {
            const found = findSystem(a, t.io, &places, &.{cand}) orelse continue;
            const granted = for (probe_job.grants) |g| {
                if (mem.eql(u8, mem.span(g.path), found.real)) break true;
            } else false;
            if (!granted) break :blk found.real;
        }
        break :blk "/etc/passwd";
    };
    try writeDynamicProbeElf(a, temp.dir, t.io, "work/image", loader, target.name, unrelated, secret);

    // Unconfined control: dynamic loader succeeds and the probe opens `unrelated`, exiting 20.
    try t.expectEqual(@as(usize, 20), tryExec(image.ptr));

    const job = try worker.parse(a, &.{ "worker", limits_arg, image, source, out, "+exec" });
    // Negative A/B control: removing the target library's grant causes the dynamic loader to fail under Landlock.
    var stripped: ArrayList(rules.Grant) = .empty;
    for (job.grants) |g| {
        if (!mem.eql(u8, mem.span(g.path), target.real)) try stripped.append(a, g);
    }
    var without_target = job;
    without_target.grants = stripped.items;
    try t.expectEqual(worker.Status.failed, try runProgram(a, without_target));

    // With `parse()`'s transitive DT_NEEDED grants, ld-linux loads `target` + all transitive deps cleanly, while
    // `unrelated` in `/usr/lib` and `other/secret` remain refused (exit 0 -> Status.done).
    try t.expectEqual(worker.Status.done, try runProgram(a, job));
}

test "rust.host a confined process writes its per-run HOME and XDG_CACHE_HOME without exec or host HOME access" {
    if (builtin.os.tag != .linux or !rules.supported()) return error.SkipZigTest;
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var temp = t.tmpDir(.{});
    defer temp.cleanup();
    for ([_]S{
        "work",                "work/source",     "work/out",  "work/out.home",
        "work/out.home/cache", "work/shims",      "work/priv", "work/priv/ask",
        "other",               "other/host_home",
    }) |sub| try temp.dir.createDir(t.io, sub, .fromMode(0o755));
    for ([_]S{ "work/image", "other/host_home/secret" }) |file| {
        try temp.dir.writeFile(t.io, .{ .sub_path = file, .data = "x", .flags = .{ .permissions = .fromMode(0o644) } });
    }
    try Io.Dir.cwd().copyFile("/usr/bin/true", temp.dir, "work/out.home/ran", t.io, .{});

    const top = try temp.dir.realPathFileAlloc(t.io, ".", a);
    const atPath = struct {
        fn f(b: mem.Allocator, root: S, name: S) ![:0]const u8 {
            return fmt.allocPrintSentinel(b, "{s}/{s}", .{ root, name }, 0);
        }
    }.f;
    const image = try atPath(a, top, "work/image");
    const source = try atPath(a, top, "work/source");
    const out = try atPath(a, top, "work/out");
    const home = try atPath(a, top, "work/out.home");
    const shims = try atPath(a, top, "work/shims");
    const priv = try atPath(a, top, "work/priv");
    const above = try atPath(a, top, "work");
    const home_file = try atPath(a, top, "work/out.home/state");
    const cache_file = try atPath(a, top, "work/out.home/cache/item");
    const cache_moved = try atPath(a, top, "work/out.home/cache/moved");
    const home_exec = try atPath(a, top, "work/out.home/ran");
    const host_secret = try atPath(a, top, "other/host_home/secret");
    const real_home: Z = if (t.environ.getPosix("HOME")) |h|
        (try a.dupeSentinel(u8, h, 0)).ptr
    else
        host_secret.ptr;

    const p: Place = .{
        .source = source.ptr,
        .input = home.ptr,
        .new_input = home_file.ptr,
        .out = out.ptr,
        .made = cache_file.ptr,
        .moved = cache_moved.ptr,
        .link = real_home,
        .ran = home_exec.ptr,
        .secret = host_secret.ptr,
        .loose = host_secret.ptr,
        .secret_from_source = "",
        .above = above.ptr,
        .environment = "",
        .stranger = 0,
    };

    // Unconfined control: executing the binary in home and reading host secret both succeed.
    const free_exec = try attempt(a, &p, struct {
        fn f(pl: *const Place) usize {
            return tryExec(pl.ran);
        }
    }.f, null);
    try t.expectEqual(@as(?usize, 0), free_exec.result);
    const free_secret = try attempt(a, &p, struct {
        fn f(pl: *const Place) usize {
            return reads(pl.secret);
        }
    }.f, null);
    try t.expect(ok(free_secret.result.?));

    const limits_arg: [:0]const u8 = "2,4194304,3000000000,60000000000,67108864,16,67108864,0";
    const jobs = [_]worker.Job{
        try worker.parse(a, &.{ "worker", limits_arg, image, source, out, "+exec", "+home", home }),
        try worker.parse(a, &.{
            "worker", limits_arg, image, source, out, "+exec", "+tools", shims, priv, "+home", home,
        }),
    };
    for (jobs) |job| {
        const rw = try attempt(a, &p, struct {
            fn f(pl: *const Place) usize {
                if (modeOf(pl.above) != 0o40755) return refusal(1);
                for ([_]usize{
                    writes(pl.new_input),
                    reads(pl.new_input),
                    writes(pl.made),
                    linux.rename(pl.made, pl.moved),
                    reads(pl.moved),
                    linux.syscall3(.fchmodat, cwd, @intFromPtr(pl.moved), 0o600),
                    linux.unlink(pl.moved),
                    linux.unlink(pl.new_input),
                }) |r| {
                    if (!ok(r)) return r;
                }
                return 0;
            }
        }.f, job);
        try t.expectEqual(worker.Status.done, rw.status);
        try t.expectEqual(@as(?usize, 0), rw.result);

        // Setuid chmod inside HOME, reading simulated/real host HOME, and execve inside HOME are all refused.
        const denied_acts = [_]*const fn (*const Place) usize{
            struct {
                fn f(pl: *const Place) usize {
                    _ = writes(pl.new_input);
                    defer _ = linux.unlink(pl.new_input);
                    return linux.syscall3(.fchmodat, cwd, @intFromPtr(pl.new_input), 0o4755);
                }
            }.f,
            struct {
                fn f(pl: *const Place) usize {
                    return reads(pl.secret);
                }
            }.f,
            struct {
                fn f(pl: *const Place) usize {
                    return stat(pl.secret);
                }
            }.f,
            struct {
                fn f(pl: *const Place) usize {
                    const argv = [_:null]?Z{pl.ran};
                    const env = [_:null]?Z{};
                    return linux.execve(pl.ran, &argv, &env);
                }
            }.f,
        };
        for (denied_acts) |act| {
            const bound = try attempt(a, &p, act, job);
            try t.expectEqual(worker.Status.done, bound.status);
            try t.expect(refuses(linux.errno(bound.result.?)));
        }
        // Real host HOME cannot be opened as a directory either (when distinct from our tmpdir ancestor).
        if (!mem.startsWith(u8, top, mem.span(real_home))) {
            const host_open = try attempt(a, &p, struct {
                fn f(pl: *const Place) usize {
                    return opened(pl.link, .{ .DIRECTORY = true });
                }
            }.f, job);
            try t.expectEqual(worker.Status.done, host_open.status);
            try t.expect(refuses(linux.errno(host_open.result.?)));
        }
    }
    // OUT_DIR stayed untouched (no home/cache files written into it).
    var out_dir = try temp.dir.openDir(t.io, "work/out", .{ .iterate = true });
    defer out_dir.close(t.io);
    var it = out_dir.iterate();
    try t.expectEqual(@as(?Io.Dir.Entry, null), try it.next(t.io));
}
