//! `blaze mcp`: the REPL for a model, over stdin and stdout. See docs/repl.md.
//! This process keeps the session and talks. Each cell runs in a process of its own, `blaze mcp --cell`, so that neither
//! a crash nor what a test prints reaches the protocol, and so that a cell can be stopped. That process ends itself and
//! its group when its stdin ends, so it also goes when this one is killed.
const std = @import("std");
const builtin = @import("builtin");
const mcp = @import("mcp.zig");
const words = @import("mcp_text.zig");
const repl = @import("repl_cmd.zig");
const cells = @import("repl_session.zig");
const engine = @import("cell.zig");
const eval_cmd = @import("eval_cmd.zig");
const common = @import("../fast/command.zig");
const confined = @import("../project/confined.zig");
const commands = @import("../project/commands.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const windows = builtin.os.tag == .windows;

pub const usage = "blaze mcp [--session NAME] [--grant net | fs=ro:PATH | fs=rw:PATH | env=NAME] [--limit SECONDS]  (serves the REPL to an agent over stdin and stdout)";

/// Of what one cell prints. The file that holds it must not fill the disk.
const most_output = 64 << 20;

pub fn run(a: A, io: Io, args: []const S, stdout: *Io.Writer, stderr: *Io.Writer) !u8 {
    const inner = args.len != 0 and common.eq(args[0], "--cell");
    var limit: ?u32 = null;
    var rest: std.ArrayList(S) = .empty;
    var i: usize = @intFromBool(inner);
    while (i < args.len) : (i += 2) {
        const pair = args[i..@min(i + 2, args.len)];
        if (pair.len != 2 or !common.eq(pair[0], "--limit")) {
            try rest.appendSlice(a, pair);
            continue;
        }
        const seconds = std.fmt.parseInt(u32, pair[1], 10) catch 0;
        if (limit != null or seconds == 0) return common.diagnose("--limit takes one whole number of seconds, 1 or more", .{});
        limit = seconds;
    }
    const given = try eval_cmd.parseFlags(a, rest.items) orelse return common.diagnose("usage: " ++ usage, .{});
    if (inner) return one(a, io, given.options, stdout, stderr);
    try checkGrants(a, io, given.options);
    var named: std.ArrayList(S) = .empty;
    for (given.grants, 0..) |word, at| if (at % 2 == 1) try named.append(a, word);
    var server: Server = .{
        .io = io,
        .machine = .init(std.heap.smp_allocator, .{
            .version = @import("sources").version,
            .description = try words.describe(a, limit orelse 60, named.items),
            .writes = given.options.write.len != 0,
            .net = given.options.net,
        }),
        .net = given.options.net,
        .limit = limit orelse 60,
        .argv = try std.mem.concat(a, S, &.{ &.{ try std.process.executablePathAlloc(io, a), "mcp", "--cell" }, given.grants }),
        .session = repl.Session.open(a, io, given.session) catch |err| return if (err == error.SessionBusy) common.diagnose("another process writes to session {s}: close it or name another", .{given.session.?}) else err,
    };
    try server.serve();
    return 0;
}

/// A wrong grant would fail each cell with an error that the person never sees.
fn checkGrants(a: A, io: Io, o: commands.RunOptions) !void {
    const cwd = Io.Dir.cwd();
    const env = try confined.environment(a);
    for (o.env) |name| if (env.get(name) == null) return common.diagnose("cannot grant env={s}: blaze was started without this variable", .{name});
    for ([_][]const S{ o.read, o.write }) |paths| for (paths) |path| {
        const real = cwd.realPathFileAlloc(io, path, a) catch |err| return common.diagnose("cannot grant {s}: {t}", .{ path, err });
        if (paths.ptr != o.write.ptr) continue;
        // There lie the programs of the next cells.
        const own = cwd.realPathFileAlloc(io, try std.fs.path.join(a, &.{ try commands.userHome(), ".blaze" }), a) catch |err| if (err == error.FileNotFound) continue else return err;
        confined.checkWrite(own, real, builtin.os.tag == .macos) catch return common.diagnose("cannot grant writes to {s}, because a cell could then change {s} and with it its own rights", .{ path, own });
    };
}

const Server = struct {
    io: Io,
    machine: mcp.Machine,
    session: repl.Session,
    argv: []const S,
    net: bool,
    /// Seconds for one cell.
    limit: u32,
    /// Guards all of the above and `leash`, and stdout.
    lock: Io.Mutex = .init,
    called: Io.Condition = .init,
    /// The stdin of the running cell. Closing it ends the cell.
    leash: ?Io.File = null,

    /// Until the client closes stdin.
    fn serve(s: *Server) !void {
        var buffer: [64 << 10]u8 = undefined;
        var started = false;
        while (true) {
            const n = Io.File.stdin().readStreaming(s.io, &.{&buffer}) catch |err| if (err == error.EndOfStream) break else return err;
            s.lock.lockUncancelable(s.io);
            defer s.lock.unlock(s.io);
            try s.machine.feed(buffer[0..n]);
            try s.send();
            if (s.machine.stopping) s.stop();
            if (s.machine.waiting.items.len == 0) continue;
            // The parser of declarations uses the stack for nested source, as on the first thread.
            if (!started) (try std.Thread.spawn(.{ .stack_size = 256 << 20 }, work, .{s})).detach();
            started = true;
            s.called.signal(s.io);
        }
        // Nobody unlocks it: a cell that ends from here on neither answers nor changes the session.
        s.lock.lockUncancelable(s.io);
        s.stop();
        s.session.close();
    }

    fn stop(s: *Server) void {
        if (s.leash) |f| f.close(s.io);
        s.leash = null;
    }

    fn send(s: *Server) !void {
        try Io.File.stdout().writeStreamingAll(s.io, s.machine.out.written());
        s.machine.out.clearRetainingCapacity();
    }

    fn work(s: *Server) void {
        s.answer() catch |err| {
            std.debug.print("blaze mcp: {t}\n", .{err});
            std.process.exit(1);
        };
    }

    fn answer(s: *Server) !void {
        s.lock.lockUncancelable(s.io);
        while (true) {
            const call = s.machine.next() orelse {
                s.called.waitUncancelable(s.io, &s.lock);
                continue;
            };
            const snapshot = s.session.snapshot;
            s.lock.unlock(s.io);
            var arena: std.heap.ArenaAllocator = .init(std.heap.page_allocator);
            defer arena.deinit();
            const a = arena.allocator();
            const said = s.cell(a, snapshot, call.code) catch |err| Said{ .text = try std.fmt.allocPrint(a, "blaze mcp: {t}", .{err}), .failed = true };
            s.lock.lockUncancelable(s.io);
            var text = said.text;
            var failed = said.failed;
            if (!failed and !s.machine.stopping) s.keep(a, call.code) catch |err| {
                text = try std.fmt.allocPrint(a, "{s}\nblaze mcp: the session does not have this declaration: {t}", .{ text, err });
                failed = true;
            };
            try s.machine.finish(text, failed);
            try s.send();
        }
    }

    /// The cell's process checked the declaration against the same snapshot.
    fn keep(s: *Server, a: A, code: S) !void {
        const text = trimmed(code);
        if (std.mem.startsWith(u8, text, ":")) return;
        const item = try cells.declaration(a, text) orelse return;
        try s.session.accept(.{ .status = 0, .diagnostics_text = "", .snapshot = try cells.append(a, s.session.snapshot, item) });
    }

    const Said = struct { text: S, failed: bool };

    fn cell(s: *Server, a: A, snapshot: S, code: S) !Said {
        const io = s.io;
        var env = try confined.environment(a);
        // A cell that is stopped does not remove its own folders, so they are all in this one.
        const room = try confined.scratch(a, io, &env);
        defer Io.Dir.cwd().deleteTree(io, room) catch |err| std.debug.print("not removed: {s}: {t}\n", .{ room, err });
        for (confined.temps) |name| try env.put(name, room);
        const log = try Io.Dir.cwd().createFile(io, try std.fs.path.join(a, &.{ room, "said" }), .{ .read = true, .exclusive = true });
        defer log.close(io);
        var child = try std.process.spawn(io, .{
            .argv = s.argv,
            .stdin = .pipe,
            .stdout = .{ .file = log },
            .stderr = .{ .file = log },
            .environ_map = &env,
            .pgid = if (windows) null else 0,
        });
        defer child.kill(io);
        {
            s.lock.lockUncancelable(io);
            defer s.lock.unlock(io);
            s.leash = child.stdin.?;
            child.stdin = null;
            if (s.machine.stopping) s.stop() else {
                var sizes: [2]u64 = .{ snapshot.len, code.len };
                // It reads all of this before it does anything else. When it cannot, its end says more than this error.
                for ([_]S{ std.mem.asBytes(&sizes), snapshot, code }) |part| s.leash.?.writeStreamingAll(io, part) catch break;
            }
        }
        var watch: Watch = .{ .server = s, .log = log };
        const watcher = try std.Thread.spawn(.{}, Watch.run, .{&watch});
        const term = child.wait(io);
        watch.ended.set(io);
        watcher.join();
        {
            s.lock.lockUncancelable(io);
            defer s.lock.unlock(io);
            s.stop();
        }
        var clip: words.Clip = .{};
        var buffer: [64 << 10]u8 = undefined;
        var at: u64 = 0;
        while (true) {
            const n = try log.readPositionalAll(io, &buffer, at);
            clip.add(buffer[0..n]);
            at += n;
            if (n != buffer.len) break;
        }
        return explain(a, try term, watch.why, code, try clip.text(a), try Io.Dir.cwd().realPathFileAlloc(io, ".", a), s.net);
    }
};

const Stop = union(enum) { seconds: u32, output };

/// Ends the cell of a server that takes too long or prints too much.
const Watch = struct {
    server: *Server,
    log: Io.File,
    ended: Io.Event = .unset,
    /// Read after the thread has ended.
    why: ?Stop = null,

    fn run(w: *Watch) void {
        const io = w.server.io;
        const start = Io.Timestamp.now(io, .awake);
        const last: i96 = @as(i96, w.server.limit) * std.time.ns_per_s;
        while (true) {
            const left = last - start.untilNow(io, .awake).nanoseconds;
            const pause: Io.Timeout = .{ .duration = .{ .raw = .fromNanoseconds(@max(1, @min(left, 100 * std.time.ns_per_ms))), .clock = .awake } };
            if (w.ended.waitTimeout(io, pause)) |_| return else |err| switch (err) {
                error.Timeout => {},
                error.Canceled => return,
            }
            w.why = if (start.untilNow(io, .awake).nanoseconds >= last) .{ .seconds = w.server.limit } else if ((w.log.length(io) catch 0) > most_output) .output else continue;
            w.server.lock.lockUncancelable(io);
            defer w.server.lock.unlock(io);
            return w.server.stop();
        }
    }
};

fn explain(a: A, term: std.process.Child.Term, stopped: ?Stop, code: S, text: S, cwd: S, net: bool) !Server.Said {
    if (!term.success()) if (stopped) |why| {
        const cause = switch (why) {
            .seconds => |n| try std.fmt.allocPrint(a, "blaze: this cell was stopped after {d} s, the limit for one cell. Do less in one cell. Only the person can allow more, when they start it: blaze mcp --limit SECONDS", .{n}),
            .output => "blaze: this cell was stopped because it printed more than 64 MiB.",
        };
        const printed = if (text.len == 0) "It had printed nothing." else "What it printed until then is above.";
        return .{ .text = try std.fmt.allocPrint(a, "{s}{s}{s}\n{s}", .{ text, if (text.len == 0 or std.mem.endsWith(u8, text, "\n")) "" else "\n", cause, printed }), .failed = true };
    };
    const end: S = switch (term) {
        // 128 and more: a signal ended the program, and it had no chance to say so.
        .exited => |status| if (status == 0 or (status < 128 and text.len != 0)) "" else if (status < 128) try std.fmt.allocPrint(a, "exit status {d}", .{status}) else try std.fmt.allocPrint(a, "the program was ended by signal {d}", .{status - 128}),
        .signal, .stopped => |signal| try std.fmt.allocPrint(a, "the compiler was ended by signal {d}", .{@backingInt(signal)}),
        .unknown => |status| try std.fmt.allocPrint(a, "the compiler ended with {d}", .{status}),
    };
    const failed = !term.success();
    const all = try std.mem.concat(a, u8, &.{ text, end, try words.advice(a, code, text, cwd, net) orelse "" });
    // Some clients take no empty text.
    return .{ .text = if (all.len == 0) "(no output)" else all, .failed = failed };
}

fn trimmed(code: S) S {
    return std.mem.trim(u8, code, " \t\r\n");
}

/// The process of one cell.
fn one(a: A, io: Io, options: commands.RunOptions, stdout: *Io.Writer, stderr: *Io.Writer) !u8 {
    const stdin = Io.File.stdin();
    var buffer: [4096]u8 = undefined;
    var in = stdin.readerStreaming(io, &buffer);
    const sizes = [2]u64{ try in.interface.takeInt(u64, builtin.cpu.arch.endian()), try in.interface.takeInt(u64, builtin.cpu.arch.endian()) };
    if (sizes[0] > 64 << 20 or sizes[1] > mcp.limit) return error.InvalidCell;
    const snapshot = try in.interface.readAlloc(a, @intCast(sizes[0]));
    const code = try in.interface.readAlloc(a, @intCast(sizes[1]));
    (try std.Thread.spawn(.{}, follow, .{ io, stdin })).detach();
    const text = trimmed(code);
    if (std.mem.startsWith(u8, text, ":")) return repl.command(a, io, text, stdout, stderr);
    const result = engine.evaluate(a, io, .{ .text = text, .options = options, .snapshot = snapshot, .interactive = true, .stream_stdout = true }) catch |err| {
        try engine.refuse(stderr, err);
        return 2;
    };
    try stdout.writeAll(result.output);
    try stdout.flush();
    try stderr.writeAll(result.diagnostics_text);
    return result.status;
}

/// Ends this process, and with it the program that it runs, when the server lets go.
fn follow(io: Io, stdin: Io.File) void {
    var byte: [1]u8 = undefined;
    _ = stdin.readStreaming(io, &.{&byte}) catch {};
    // The group that the server made for it. There is none when someone tries `--cell` by hand.
    if (!windows) _ = std.c.kill(-std.c.getpid(), .KILL);
    std.process.exit(1);
}

const t = std.testing;

test "mcp the end of a cell is told when its output does not tell it" {
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]struct { std.process.Child.Term, S, S, bool }{
        .{ .{ .exited = 0 }, "42\n", "42\n", false },
        .{ .{ .exited = 0 }, "", "(no output)", false },
        .{ .{ .exited = 1 }, "error\n", "error\n", true },
        .{ .{ .exited = 3 }, "", "exit status 3", true },
        .{ .{ .exited = 139 }, "x\n", "x\nthe program was ended by signal 11", true },
        .{ .{ .unknown = 9 }, "", "the compiler ended with 9", true },
    }) |case| {
        const got = try explain(a, case[0], null, "1", case[1], "/w", false);
        try t.expectEqualStrings(case[2], got.text);
        try t.expectEqual(case[3], got.failed);
    }
    // No signal ends a process there.
    if (comptime windows) return;
    const killed: std.process.Child.Term = .{ .signal = .KILL };
    try t.expect(std.mem.startsWith(u8, (try explain(a, killed, .{ .seconds = 60 }, "1", "row", "/w", false)).text, "row\nblaze: this cell was stopped after 60 s"));
    try t.expect(std.mem.endsWith(u8, (try explain(a, killed, .output, "1", "", "/w", false)).text, "It had printed nothing."));
    // It ended by itself just before.
    try t.expectEqualStrings("42\n", (try explain(a, .{ .exited = 0 }, .{ .seconds = 60 }, "1", "42\n", "/w", false)).text);
}
