//! Runs one build script, macro program or C compiler, confined and within limits. The arguments and the status are
//! those of worker.c, which does this on macOS. It is alone in its process and calls the system without a libc.
const std = @import("std");
const builtin = @import("builtin");
const linux = std.os.linux;
const rules = @import("linux_rules.zig");
const answers = @import("linux_answers.zig");
const Tree = linux_tree.Tree;
const read = linux_tree.read;
const A = std.mem.Allocator;
const S = []const u8;
const linux_tree = @import("linux_tree.zig");
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const fs = std.fs;
const testing = std.testing;
const Z = [:0]const u8;
const Fd = linux.fd_t;

/// As in worker.c.
pub const Status = enum(u8) {
    done = 0,
    arguments = 64,
    preparation = 65,
    directory = 66,
    confinement = 67,
    variable = 68,
    image = 69,
    entry = 70,
    supervisor = 71,
    failed = 72,
    clock = 73,
    memory = 74,
    busy = 75,
    processes = 76,
    tool_killed = 77,
    processor = 78,
    file_size = 79,
};

pub const Limits = struct {
    cpu: u64,
    file: u64,
    wall: u64,
    all: u64,
    memory: u64,
    processes: u64 = linux_tree.most,
};

/// Only a script with tools reads these: libsodium aborts without them.
pub const random = [_]rules.Grant{
    .{ .path = "/dev/urandom", .rights = .{ .read_file = true } },
    .{ .path = "/dev/random", .rights = .{ .read_file = true } },
};

/// What to run, once everything about it is known.
pub const Job = struct {
    limits: Limits,
    grants: []const rules.Grant,
    known: []const S,
    cwd: Z,
    /// Whether it may start others.
    forks: bool,
    /// Bytes that each process of the run has from the one that it is a copy of, where that is large, as a test program
    /// is. They do not count. The worker itself is small.
    copied: u64 = 0,
    /// The pinned C compiler rather than a guest that called for it.
    tool: bool = false,
    /// Optional file inside the tool cache opened read-only as standard input.
    stdin: ?Z = null,
    /// Where requests to the driver lie, which works for the guest meanwhile.
    ask: ?Z = null,
    start: union(enum) {
        program: struct { image: Z, args: [:null]const ?[*:0]const u8, env: [:null]const ?[*:0]const u8 },
        /// For tests. It has the files that the test has.
        call: struct { context: *const anyopaque, run: *const fn (*const anyopaque) noreturn },
    },
};

pub fn main(init: std.process.Init.Minimal) u8 {
    var arena = heap.ArenaAllocator.init(heap.page_allocator);
    const a = arena.allocator();
    const args = init.args.toSlice(a) catch return @backingInt(Status.preparation);
    const job = parse(a, args) catch |err| {
        std.debug.print("{t}\n", .{err});
        return @backingInt(switch (err) {
            error.HostArguments => Status.arguments,
            error.HostVariable => .variable,
            error.HostLibrary => .entry,
            error.GapLandlock => .confinement,
            error.OutOfMemory => .preparation,
        });
    };
    return @backingInt(run(a, job) catch |err| {
        std.debug.print("{t}\n", .{err});
        return @backingInt(@as(Status, switch (err) {
            error.HostConfinement, error.NoListener => .confinement,
            error.HostBusy => .busy,
            else => .supervisor,
        }));
    });
}

const loader = if (builtin.cpu.arch == .x86_64) "/lib64/ld-linux-x86-64.so.2" else "/lib/ld-linux-aarch64.so.1";
/// Those that our programs name, and what they need. Everything else beside them stays closed, because the loader would
/// also run a file that the guest may only read.
const libraries = [_]S{ "libc.so.6", "libm.so.6", "libgcc_s.so.1", "libpthread.so.0", "libdl.so.2", "librt.so.1" };

pub fn parse(a: A, args: []const Z) !Job {
    if (args.len < 5) return error.HostArguments;
    if (!rules.supported()) return error.GapLandlock;
    var numbers: [6]u64 = undefined;
    var it = mem.splitScalar(u8, args[1], ',');
    for (&numbers) |*n| {
        n.* = fmt.parseInt(u64, it.next() orelse return error.HostArguments, 10) catch return error.HostArguments;
    }
    if (it.next() != null) return error.HostArguments;
    if (numbers[5] == 0 or numbers[5] > linux_tree.max) return error.HostArguments;
    const image, const source, const out = args[2..5].*;
    var grants: ArrayList(rules.Grant) = .empty;
    var env: ArrayList(?[*:0]const u8) = .empty;
    var rest = args[5..];
    var job: Job = .{
        .limits = .{
            .cpu = numbers[0],
            .file = numbers[1],
            .wall = numbers[2],
            .all = numbers[3],
            .memory = numbers[4],
            .processes = numbers[5],
        },
        .grants = undefined,
        .known = undefined,
        .cwd = source,
        .forks = false,
        .start = undefined,
    };
    var known: ArrayList(S) = .empty;
    try known.appendSlice(a, &.{ source, out });
    var own = rules.Rights.own;
    const runs: rules.Rights = .{ .read_file = true, .read_dir = true, .execute = true };
    try grants.appendSlice(
        a,
        &.{
            .{ .path = image, .rights = runs, .required = true },
            .{ .path = source, .rights = .read, .required = true },
        },
    );
    var tools: ?Z = null;
    var shims: ?Z = null;
    if (rest.len > 2 and is(rest[0], "+tool")) {
        job.tool = true;
        job.forks = true;
        const store = rest[1];
        job.cwd = rest[2];
        try known.appendSlice(a, &.{ store, image });
        try grants.append(a, .{ .path = store, .rights = own, .required = true });
        rest = rest[3..];
        if (rest.len > 0 and is(rest[0], "+stdin")) {
            if (rest.len < 2 or !insideStore(store, rest[1])) return error.HostArguments;
            job.stdin = rest[1];
            rest = rest[2..];
        }
        if (rest.len > 0 and rest[0].len > 0 and rest[0][0] == '+') return error.HostArguments;
    } else if (rest.len > 0 and is(rest[0], "+exec")) {
        rest = rest[1..];
        if (rest.len > 1 and is(rest[0], "+library")) {
            try grants.append(a, .{ .path = rest[1], .rights = .{ .read_file = true }, .required = true });
            rest = rest[2..];
            if (rest.len > 0 and is(rest[0], "+tools")) return error.HostArguments;
        }
        if (rest.len > 2 and is(rest[0], "+tools")) {
            job.forks = true;
            // What the guest compiled there.
            own.execute = true;
            shims, tools = .{ rest[1], rest[2] };
            job.ask = try fmt.allocPrintSentinel(a, "{s}/ask", .{rest[2]}, 0);
            try grants.appendSlice(a, &.{
                .{ .path = rest[1], .rights = runs, .required = true },
                .{ .path = rest[2], .rights = .read, .required = true },
                .{
                    .path = job.ask.?,
                    .rights = .{
                        .read_file = true,
                        .read_dir = true,
                        .write_file = true,
                        .make_reg = true,
                        .remove_file = true,
                        .truncate = true,
                    },
                    .required = true,
                },
            });
            rest = rest[3..];
            // Immutable build-dependency directories whose programs a script with tools may start.
            while (rest.len != 0 and is(rest[0], "+exec-read")) {
                if (rest.len < 2 or rest[1].len < 2 or rest[1][0] != '/') return error.HostArguments;
                try grants.append(a, .{ .path = rest[1], .rights = runs, .required = true });
                try known.append(a, rest[1]);
                rest = rest[2..];
            }
        }
    } else return error.HostLibrary;
    if (rest.len != 0 and (is(rest[0], "+exec") or is(rest[0], "+tools") or is(rest[0], "+library") or
        is(rest[0], "+exec-read")))
    {
        return error.HostArguments;
    }
    try grants.append(a, .{ .path = out, .rights = own, .required = true });
    // A script knows by name what it may read, as a `build-reads` path or the directory of a dependency, so the
    // directories above it are there for it: `realpath` asks of each whether it is a link.
    while (rest.len != 0 and rest[0].len != 0 and rest[0][0] == '/') : (rest = rest[1..]) {
        try grants.append(a, .{ .path = rest[0], .rights = .read, .required = true });
        try known.append(a, rest[0]);
    }
    if (rest.len != 0 and is(rest[0], "+exec-read")) return error.HostArguments;
    try grants.append(a, .{ .path = "/dev/null", .rights = .{ .read_file = true, .write_file = true } });
    if (job.forks) try grants.appendSlice(a, &random);
    // It is not there on a system whose programs are all static.
    if (try real(a, loader)) |path| {
        try grants.append(a, .{ .path = path, .rights = .{ .read_file = true, .execute = true } });
        try grants.append(a, .{ .path = "/etc/ld.so.cache", .rights = .{ .read_file = true } });
        const beside = fs.path.dirname(path).?;
        const places = [_]S{
            beside,
            "/lib/" ++ @tagName(builtin.cpu.arch) ++ "-linux-gnu",
            "/lib64",
            "/usr/lib64",
            "/lib",
            "/usr/lib",
        };
        for (libraries) |name| {
            for (places) |place| {
                if (try real(a, try fs.path.joinZ(a, &.{ place, name }))) |file| {
                    try grants.append(a, .{ .path = file, .rights = .{ .read_file = true } });
                }
            }
        }
    }
    while (rest.len != 0 and !(job.tool and is(rest[0], "--"))) : (rest = rest[1..]) try set(a, &env, rest[0]);
    if (!job.tool) {
        for ([_]S{ "CARGO_MANIFEST_DIR", "OUT_DIR" }, [_]Z{ source, out }) |name, value| {
            try set(a, &env, try fmt.allocPrintSentinel(a, "{s}={s}", .{ name, value }, 0));
        }
    }
    // After the variables of the script, of which none may be the loader's.
    if (shims) |path| {
        try env.append(a, (try fmt.allocPrintSentinel(a, "LD_PRELOAD={s}/libblaze-host-parents.so", .{path}, 0)).ptr);
    }
    if (tools) |path| try set(a, &env, try fmt.allocPrintSentinel(a, "BLAZE_TOOLS={s}", .{path}, 0));
    if (job.tool and rest.len == 0) return error.HostArguments;
    const words = try a.allocSentinel(?[*:0]const u8, @max(1, rest.len), null);
    if (job.tool) {
        for (words, rest) |*to, word| {
            to.* = word.ptr;
        }
    }
    words[0] = image.ptr;
    job.grants = grants.items;
    job.known = known.items;
    job.start = .{ .program = .{ .image = image, .args = words, .env = try env.toOwnedSliceSentinel(a, null) } };
    return job;
}

fn is(word: S, option: S) bool {
    return mem.eql(u8, word, option);
}

fn insideStore(store: S, path: S) bool {
    if (store.len == 0 or !mem.startsWith(u8, path, store) or path.len <= store.len or path[store.len] != '/') {
        return false;
    }
    // Reject path traversal components so `+stdin` stays strictly inside the tool cache.
    var parts = mem.splitScalar(u8, path[store.len + 1 ..], '/');
    while (parts.next()) |part| {
        if (part.len == 0 or mem.eql(u8, part, ".") or mem.eql(u8, part, "..")) return false;
    }
    return true;
}

/// The last value of a name counts.
fn set(a: A, env: *ArrayList(?[*:0]const u8), pair: Z) !void {
    const end = mem.findScalar(u8, pair, '=') orelse return error.HostVariable;
    const name = pair[0 .. end + 1];
    // The loader reads these.
    if (mem.startsWith(u8, name, "LD_") or is(name, "GLIBC_TUNABLES=")) return error.HostVariable;
    for (env.items) |*old| {
        if (mem.startsWith(u8, mem.span(old.*.?), name)) {
            old.* = pair.ptr;
            return;
        }
    }
    try env.append(a, pair.ptr);
}

/// Null when there is no such file.
fn real(a: A, path: Z) error{OutOfMemory}!?Z {
    const opened = linux.open(path, .{ .PATH = true, .CLOEXEC = true }, 0);
    if (linux.errno(opened) != .SUCCESS) return null;
    defer _ = linux.close(@intCast(opened));
    var link: [32]u8 = undefined;
    var buffer: [4096]u8 = undefined;
    const n = linux.readlink(
        fmt.bufPrintSentinel(&link, "/proc/self/fd/{d}", .{opened}, 0) catch unreachable,
        &buffer,
        buffer.len,
    );
    if (linux.errno(n) != .SUCCESS or n == buffer.len) return null;
    return try a.dupeSentinel(u8, buffer[0..n], 0);
}

var stopped: std.atomic.Value(bool) = .init(false);

fn stop(_: linux.SIG) callconv(.c) void {
    stopped.store(true, .monotonic);
}

/// Nothing of the run is left when this returns.
pub fn run(a: A, job: Job) !Status {
    std.debug.assert(job.limits.processes > 0);
    std.debug.assert(job.limits.processes <= linux_tree.max);
    const parent = linux.getppid();
    try room(job.limits.memory);
    const subreaper = 36;
    if (linux.errno(linux.prctl(subreaper, 1, 0, 0, 0)) != .SUCCESS) return error.HostConfinement;
    const act: linux.Sigaction = .{ .handler = .{ .handler = stop }, .mask = linux.sigemptyset(), .flags = 0 };
    for ([_]linux.SIG{ .TERM, .INT, .HUP }) |signal| {
        if (linux.errno(linux.sigaction(signal, &act, null)) != .SUCCESS) return error.HostSignals;
    }
    const program = try rules.guest(a, job.forks);
    const up = try pipe();
    defer _ = linux.close(up[0]);
    const down = try pipe();
    defer _ = linux.close(down[1]);
    const forked = linux.fork();
    if (forked == 0) child(job, program, .{ .tell = up[1], .hear = down[0] });
    _ = linux.close(up[1]);
    _ = linux.close(down[0]);
    if (linux.errno(forked) != .SUCCESS) return error.HostBusy;
    var tree: Tree = .of(a, @intCast(job.limits.processes));
    const pid: linux.pid_t = @intCast(forked);
    const listener = switch (answers.take(pid, up[0], down[1]) catch |err| {
        try tree.clear();
        return err;
    }) {
        .listener => |fd| fd,
        .failed => |why| {
            try tree.clear();
            return @fromBackingInt(@as(u8, @intCast(why)));
        },
    };
    const result = watch(
        job,
        .{ .grants = job.grants, .known = job.known, .listener = listener, .tree = &tree },
        pid,
        parent,
    );
    // A guest that still waits for an answer waits no longer.
    _ = linux.close(listener);
    try tree.clear();
    // Empty when it became its program.
    var why: u32 = undefined;
    if (linux.read(up[0], @ptrCast(&why), 4) == 4) return @fromBackingInt(@as(u8, @intCast(why & ~answers.failed)));
    return result;
}

/// What is ready for a new run, as the system estimates it. Every guest that runs counts, whoever started it.
fn room(memory: u64) !void {
    // What the person's own programs keep, at most.
    const spare = 4 << 30;
    for (0..600) |_| {
        var text: [4096]u8 = undefined;
        const said = read("/proc/meminfo", &text) orelse return error.HostMemoryUnknown;
        const all = number(said, "MemTotal:") orelse return error.HostMemoryUnknown;
        const free = number(said, "MemAvailable:") orelse return error.HostMemoryUnknown;
        if (free >= memory + @min(spare, all / 4)) return;
        const pause = linux.timespec{ .sec = 0, .nsec = 100 * std.time.ns_per_ms };
        _ = linux.nanosleep(&pause, null);
    }
    return error.HostBusy;
}

/// Bytes of this process that are in memory.
pub fn resident() !u64 {
    var text: [256]u8 = undefined;
    var words = mem.tokenizeScalar(u8, read("/proc/self/statm", &text) orelse return error.HostMemoryUnknown, ' ');
    _ = words.next();
    return try fmt.parseInt(u64, words.next() orelse return error.HostMemoryUnknown, 10) * heap.pageSize();
}

fn number(text: S, name: S) ?u64 {
    const at = mem.find(u8, text, name) orelse return null;
    var words = mem.tokenizeAny(u8, text[at + name.len ..], " \n");
    return (fmt.parseInt(u64, words.next() orelse return null, 10) catch return null) * 1024;
}

pub fn pipe() error{HostPipe}![2]Fd {
    var ends: [2]Fd = undefined;
    return if (linux.errno(linux.pipe2(&ends, .{ .CLOEXEC = true })) == .SUCCESS) ends else error.HostPipe;
}

/// After a fork, so only system calls.
fn child(job: Job, program: []const rules.Filter, ends: answers.Ends) noreturn {
    const fail = struct {
        fn now(tell: Fd, why: Status) noreturn {
            const word: u32 = answers.failed | @as(u32, @backingInt(why));
            _ = linux.write(tell, @ptrCast(&word), 4);
            linux.exit_group(1);
        }
    }.now;
    const ok = struct {
        fn ok(result: usize) bool {
            return linux.errno(result) == .SUCCESS;
        }
    }.ok;
    // A supervisor that ended lets nothing run on.
    if (!ok(linux.prctl(@backingInt(linux.PR.SET_PDEATHSIG), @backingInt(linux.SIG.KILL), 0, 0, 0)) or
        !ok(linux.syscall0(.setsid)))
    {
        fail(ends.tell, .preparation);
    }
    const files: u64 = if (job.tool) 1024 else 64;
    // The supervisor counts the time of all of them, and names the limit. It reads whole ticks, so one that the kernel
    // ended at the limit itself would stay just below it and look like a run that waits. The kernel's own limit is
    // therefore a second later.
    for ([_]linux.rlimit_resource{
        .CORE,
        .CPU,
        .FSIZE,
        .NOFILE,
    }, [_]u64{ 0, job.limits.cpu + 1, job.limits.file, files }) |kind, most| {
        if (!ok(linux.setrlimit(kind, &.{ .cur = most, .max = most }))) fail(ends.tell, .preparation);
    }
    const input = linux.open(job.stdin orelse "/dev/null", .{ .CLOEXEC = true, .NOFOLLOW = job.stdin != null }, 0);
    if (!ok(input)) fail(ends.tell, .preparation);
    if (input != 0) {
        if (!ok(linux.dup2(@intCast(input), 0))) fail(ends.tell, .preparation);
    } else if (!ok(linux.fcntl(0, linux.F.SETFD, 0))) {
        fail(ends.tell, .preparation);
    }
    // The program itself gets none of the driver's files.
    if (!ok(linux.close_range(3, std.math.maxInt(Fd), .{ .UNSHARE = false, .CLOEXEC = true }))) {
        fail(ends.tell, .preparation);
    }
    if (!ok(linux.chdir(job.cwd))) fail(ends.tell, .directory);
    if (answers.enter(job.grants, program, ends) != null) fail(ends.tell, .confinement);
    switch (job.start) {
        .program => |p| {
            _ = linux.execve(p.image, p.args.ptr, p.env.ptr);
            fail(ends.tell, .image);
        },
        .call => |c| {
            _ = linux.close(ends.tell);
            c.run(c.context);
        },
    }
}

fn now() u64 {
    var t: linux.timespec = undefined;
    _ = linux.clock_gettime(.MONOTONIC, &t);
    return @as(u64, @intCast(t.sec)) * std.time.ns_per_s + @as(u64, @intCast(t.nsec));
}

/// Until the first process ended, or a limit is met. Never relies on what the guest controls.
fn watch(job: Job, s: answers.Supervisor, pid: linux.pid_t, parent: linux.pid_t) !Status {
    const l = job.limits;
    std.debug.assert(s.tree.?.most == l.processes);
    const ended = linux.pidfd_open(pid, 0);
    if (linux.errno(ended) != .SUCCESS) return error.HostSupervisor;
    defer _ = linux.close(@intCast(ended));
    const start = now();
    // A second in which the guest used less than a hundredth of a processor, and no tool ran, is one that it waited.
    // The clock alone would also end a script that a loaded machine keeps from running.
    var second = start;
    var looked = start;
    var used: u64 = 0;
    var idle: u64 = 0;
    var tools = false;
    const look_each = 50 * std.time.ns_per_ms;
    while (true) {
        var ready = [_]linux.pollfd{
            .{ .fd = s.listener, .events = linux.POLL.IN, .revents = 0 },
            .{ .fd = @intCast(ended), .events = linux.POLL.IN, .revents = 0 },
        };
        const n = linux.poll(&ready, ready.len, 50);
        if (linux.errno(n) != .SUCCESS and linux.errno(n) != .INTR) return error.HostSupervisor;
        if (stopped.load(.monotonic) or linux.getppid() != parent) return .supervisor;
        if (linux.errno(n) == .SUCCESS and n != 0) {
            if (ready[0].revents & linux.POLL.IN != 0 and try s.serve() == .crowded) return .processes;
            if (ready[1].revents != 0) break;
            // Nobody can ask any more, and the first process ends.
            if (ready[0].revents == linux.POLL.HUP) _ = linux.poll(ready[1..].ptr, 1, 50);
        }
        const time = now();
        if (time - looked < look_each) continue;
        looked = time;
        const sum = try s.tree.?.look();
        if (sum.count > l.processes) return .processes;
        if (sum.bytes > l.memory + sum.count * job.copied) return .memory;
        const cpu = @max(used, sum.ticks * (std.time.ns_per_s / 100));
        if (cpu / std.time.ns_per_s >= l.cpu) return .processor;
        if (job.ask) |ask| tools = tools or try asking(ask);
        if (time - second >= std.time.ns_per_s) {
            if (!tools and cpu - used < (time - second) / 100) idle += time - second;
            second = time;
            used = cpu;
            tools = false;
        }
        if (idle > l.wall or time - start > l.all) return .clock;
    }
    var status: i32 = 0;
    if (linux.errno(linux.waitpid(pid, &status, 0)) != .SUCCESS) return error.HostSupervisor;
    const word: u32 = @bitCast(status);
    const signal: linux.SIG = @fromBackingInt(@intCast(word & 0x7f));
    if (word & 0x7f == 0) return if (word >> 8 & 0xff == 0) .done else .failed;
    // A tool that a signal ended said nothing about its input.
    if (signal == .XCPU) return .processor;
    if (signal == .XFSZ) return .file_size;
    if (job.tool) return .tool_killed;
    // The system does this when memory runs out.
    if (signal == .KILL) return .busy;
    std.debug.print("\nended by signal {d}\n", .{word & 0x7f});
    return .failed;
}

/// The driver takes a request away once its answer is there. A half-written one has no such name yet.
fn asking(path: Z) !bool {
    const opened = linux.open(path, .{ .DIRECTORY = true, .CLOEXEC = true }, 0);
    if (linux.errno(opened) != .SUCCESS) return false;
    defer _ = linux.close(@intCast(opened));
    var buffer: [4096]u8 align(8) = undefined;
    while (true) {
        const n = linux.getdents64(@intCast(opened), &buffer, buffer.len);
        if (linux.errno(n) != .SUCCESS) return error.HostRequests;
        if (n == 0) return false;
        var at: usize = 0;
        while (at < n) {
            const size = mem.readInt(u16, buffer[at + 16 ..][0..2], .native);
            if (mem.endsWith(u8, mem.sliceTo(buffer[at + 19 .. at + size], 0), ".json")) return true;
            at += size;
        }
    }
}

test {
    _ = @import("linux_acts.zig");
}

test "rust.host a script on Linux sees the directories above what it may read, as realpath asks of each" {
    if (builtin.os.tag != .linux or !rules.supported()) return error.SkipZigTest;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const job = try parse(
        a,
        &.{ "worker", "1,1,1,1,1,16", "/x/image", "/ws/a", "/x/out", "+exec", "/ws/b/Cargo.toml", "/ws/b/src", "A=1" },
    );
    try testing.expectEqual(@as(u64, 16), job.limits.processes);
    for ([_]S{ "/ws/a", "/x/out", "/ws/b/Cargo.toml", "/ws/b/src" }) |path| {
        for (job.known) |known| {
            if (mem.eql(u8, known, path)) break;
        } else return error.TestExpectedEqual;
    }
    const tool = try parse(
        a,
        &.{ "worker", "1,1,1,1,1,256", "/x/zig", "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a", "--", "cc" },
    );
    try testing.expect(tool.tool);
    try testing.expectEqual(@as(u64, 256), tool.limits.processes);
    for ([_]Z{ "1,1,1,1,1", "1,1,1,1,1,0", "1,1,1,1,1,1025" }) |bad| {
        try testing.expectError(
            error.HostArguments,
            parse(a, &.{ "worker", bad, "/x/image", "/ws/a", "/x/out", "+exec" }),
        );
    }
}

test "rust.host linux worker accepts +stdin inside tool cache and rejects paths outside it" {
    if (builtin.os.tag != .linux or !rules.supported()) return error.SkipZigTest;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const job = try parse(
        a,
        &.{
            "worker", "1,1,1,1,1,16",   "/x/zig", "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a",
            "+stdin", "/x/cache/stdin", "/x/lib", "--",    "cc",     "-E",    "-",
        },
    );
    try testing.expectEqualStrings("/x/cache/stdin", job.stdin.?);
    for ([_][]const Z{
        &.{ "worker", "1,1,1,1,1,16", "/x/zig", "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a", "+stdin" },
        &.{
            "worker", "1,1,1,1,1,16", "/x/zig", "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a",
            "+stdin", "/etc/passwd",  "--",     "cc",    "-E",     "-",
        },
        &.{
            "worker", "1,1,1,1,1,16",       "/x/zig", "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a",
            "+stdin", "/x/cache/../secret", "--",     "cc",    "-E",     "-",
        },
        &.{
            "worker", "1,1,1,1,1,16",         "/x/zig", "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a",
            "+stdin", "/x/cache_other/stdin", "--",     "cc",    "-E",     "-",
        },
        &.{
            "worker", "1,1,1,1,1,16",   "/x/zig", "/ws/a",          "/x/out", "+tool", "/x/cache", "/ws/a",
            "+stdin", "/x/cache/stdin", "+stdin", "/x/cache/stdin", "--",     "cc",    "-E",       "-",
        },
        &.{
            "worker", "1,1,1,1,1,16", "/x/zig", "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a",
            "+exec",  "--",           "cc",     "-E",    "-",
        },
    }) |bad| {
        try testing.expectError(error.HostArguments, parse(a, bad));
    }
}

test "rust.host linux worker feeds staged stdin file to confined tool" {
    if (builtin.os.tag != .linux or !rules.supported()) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const cache_dir = try fs.path.joinZ(a, &.{ root, "cache" });
    try tmp.dir.createDirPath(t.io, "cache");
    const stdin_file = try fs.path.joinZ(a, &.{ root, "cache", "stdin" });
    const expected = "hello from confined stdin\n";
    try tmp.dir.writeFile(t.io, .{ .sub_path = "cache/stdin", .data = expected });
    const out_file = try fs.path.joinZ(a, &.{ root, "out.txt" });
    const Ctx = struct { out: Z, want: S };
    const ctx: Ctx = .{ .out = out_file, .want = expected };
    const status = try run(a, .{
        .limits = .{
            .cpu = 5,
            .file = 1 << 20,
            .wall = 5 * std.time.ns_per_s,
            .all = 10 * std.time.ns_per_s,
            .memory = 256 << 20,
        },
        .grants = &.{
            .{ .path = root, .rights = rules.Rights.own, .required = true },
            .{ .path = "/dev/null", .rights = .{ .read_file = true, .write_file = true } },
        },
        .known = &.{ root, cache_dir },
        .cwd = try a.dupeSentinel(u8, root, 0),
        .forks = false,
        .copied = try resident(),
        .tool = true,
        .stdin = stdin_file,
        .start = .{
            .call = .{
                .context = &ctx,
                .run = struct {
                    fn go(raw: *const anyopaque) noreturn {
                        const c: *const Ctx = @ptrCast(@alignCast(raw));
                        var buf: [64]u8 = undefined;
                        const n = linux.read(0, &buf, buf.len);
                        if (linux.errno(n) != .SUCCESS or !mem.eql(u8, buf[0..n], c.want)) linux.exit_group(1);
                        const fd = linux.open(c.out, .{ .ACCMODE = .WRONLY, .CREAT = true, .TRUNC = true }, 0o600);
                        if (linux.errno(fd) != .SUCCESS) linux.exit_group(2);
                        const w = linux.write(@intCast(fd), buf[0..n].ptr, n);
                        if (linux.errno(w) != .SUCCESS or w != n) linux.exit_group(3);
                        linux.exit_group(0);
                    }
                }.go,
            },
        },
    });
    try t.expectEqual(Status.done, status);
    try t.expectEqualStrings(expected, try tmp.dir.readFileAlloc(t.io, "out.txt", a, .limited(64)));

    // A symlink at the staged stdin path is refused via O_NOFOLLOW.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "target.txt", .data = "secret" });
    const symlink_path = try fs.path.joinZ(a, &.{ root, "cache", "link" });
    try tmp.dir.symLink(t.io, try fs.path.join(a, &.{ root, "target.txt" }), "cache/link", .{});
    const refused = try run(a, .{
        .limits = .{
            .cpu = 5,
            .file = 1 << 20,
            .wall = 5 * std.time.ns_per_s,
            .all = 10 * std.time.ns_per_s,
            .memory = 256 << 20,
        },
        .grants = &.{
            .{ .path = root, .rights = rules.Rights.own, .required = true },
            .{ .path = "/dev/null", .rights = .{ .read_file = true, .write_file = true } },
        },
        .known = &.{ root, cache_dir },
        .cwd = try a.dupeSentinel(u8, root, 0),
        .forks = false,
        .copied = try resident(),
        .tool = true,
        .stdin = symlink_path,
        .start = .{
            .call = .{
                .context = &ctx,
                .run = struct {
                    fn go(_: *const anyopaque) noreturn {
                        linux.exit_group(0);
                    }
                }.go,
            },
        },
    });
    try t.expectEqual(Status.preparation, refused);
}

test "rust.host linux worker grants read+execute only to +exec-read under +tools and rejects other profiles" {
    if (builtin.os.tag != .linux or !rules.supported()) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const job = try parse(a, &.{
        "worker",    "1,1,1,1,1,16", "/x/image", "/ws/a",   "/x/out",
        "+exec",     "+tools",       "/x/shims", "/x/priv", "+exec-read",
        "/deps/bin", "/ws/docs",     "A=1",
    });
    try t.expect(job.forks);
    const want_exec: rules.Rights = .{ .read_file = true, .read_dir = true, .execute = true };
    var saw_dep = false;
    var saw_docs = false;
    for (job.grants) |g| {
        const path = mem.span(g.path);
        if (mem.eql(u8, path, "/deps/bin")) {
            try t.expectEqual(want_exec, g.rights);
            saw_dep = true;
        } else if (mem.eql(u8, path, "/ws/docs")) {
            try t.expectEqual(rules.Rights.read, g.rights);
            saw_docs = true;
        }
    }
    try t.expect(saw_dep and saw_docs);
    for ([_]S{ "/deps/bin", "/ws/docs" }) |path| {
        for (job.known) |known| {
            if (mem.eql(u8, known, path)) break;
        } else return error.TestExpectedEqual;
    }
    const invalid = [_][]const Z{
        &.{ "worker", "1,1,1,1,1,16", "/x/image", "/ws/a", "/x/out", "+exec", "+exec-read", "/deps/bin" },
        &.{
            "worker", "1,1,1,1,1,16", "/x/image",  "/ws/a", "/x/out", "+exec", "+library",
            "/x/lib", "+exec-read",   "/deps/bin",
        },
        &.{
            "worker", "1,1,1,1,1,16", "/x/image",  "/ws/a", "/x/out", "+tool", "/x/cache",
            "/ws/a",  "+exec-read",   "/deps/bin", "--",    "cc",
        },
        &.{
            "worker", "1,1,1,1,1,16", "/x/image", "/ws/a", "/x/out", "+tool",      "/x/cache",
            "/ws/a",  "+exec",        "+tools",   "/x/s",  "/x/p",   "+exec-read", "/deps/bin",
            "--",     "cc",
        },
        &.{
            "worker",   "1,1,1,1,1,16", "/x/image",   "/ws/a", "/x/out", "+exec", "+tools",
            "/x/shims", "/x/priv",      "+exec-read",
        },
        &.{
            "worker",   "1,1,1,1,1,16", "/x/image",   "/ws/a", "/x/out", "+exec", "+tools",
            "/x/shims", "/x/priv",      "+exec-read", "rel",
        },
        &.{
            "worker",   "1,1,1,1,1,16", "/x/image",   "/ws/a", "/x/out", "+exec", "+tools",
            "/x/shims", "/x/priv",      "+exec-read", "/",
        },
        &.{
            "worker",   "1,1,1,1,1,16", "/x/image", "/ws/a",      "/x/out",    "+exec", "+tools",
            "/x/shims", "/x/priv",      "/ws/docs", "+exec-read", "/deps/bin",
        },
    };
    for (invalid) |argv| try t.expectError(error.HostArguments, parse(a, argv));
}
