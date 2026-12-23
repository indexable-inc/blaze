//! `blaze mcp`: the REPL for a model, over stdin and stdout. See docs/repl.md.
//! This process keeps the session and talks. Each cell runs in a process of its own, `blaze mcp --cell`, so that neither
//! a crash nor what a test prints reaches the protocol, and so that a cell can be stopped. That process ends itself and
//! its group when its stdin ends, so it also goes when this one is killed.
const std = @import("std");
const builtin = @import("builtin");
const mcp = @import("mcp.zig");
const words = @import("mcp_text.zig");
const repl = @import("repl_cmd.zig");
const behavior = @import("behavior.zig");
const engine = @import("cell.zig");
const eval_cmd = @import("eval_cmd.zig");
const common = @import("../fast/command.zig");
const confined = @import("../project/confined.zig");
const commands = @import("../project/commands.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const windows = builtin.os.tag == .windows;

pub const usage = "blaze mcp [--session NAME] [--behavior NAME=VALUE] [--grant net | fs=ro:PATH | fs=rw:PATH]  (serves the REPL to an agent over stdin and stdout)";

pub fn run(a: A, io: Io, args: []const S, stdout: *Io.Writer, stderr: *Io.Writer) !u8 {
    const inner = args.len != 0 and common.eq(args[0], "--cell");
    const given = try eval_cmd.parseFlags(a, args[@intFromBool(inner)..]) orelse return common.diagnose("usage: " ++ usage, .{});
    if (given.flags.json) return common.diagnose("usage: " ++ usage, .{});
    if (inner) return one(a, io, given.options, stdout, stderr);
    try checkGrants(a, io, given.options);
    var named: std.ArrayList(S) = .empty;
    for (given.flags.grants, 0..) |word, i| if (i % 2 == 1) try named.append(a, word);
    var server: Server = .{
        .io = io,
        .machine = .init(std.heap.smp_allocator, .{
            .version = @import("sources").version,
            .description = try words.describe(a, named.items),
            .writes = given.options.write.len != 0,
            .net = given.options.net,
        }),
        .net = given.options.net,
        .argv = try std.mem.concat(a, S, &.{ &.{ try std.process.executablePathAlloc(io, a), "mcp", "--cell" }, given.flags.grants }),
        .session = repl.Session.open(a, io, given.flags.session) catch |err| return if (err == error.SessionBusy) common.diagnose("another process writes to session {s}: close it or name another", .{given.flags.session.?}) else err,
    };
    if (given.flags.behaviors.len != 0) {
        var record = try behavior.Record.load(a, server.session.snapshot);
        for (given.flags.behaviors) |spec| if (!record.set(spec)) return error.InvalidBehavior;
        try server.session.accept(.{ .status = 0, .diagnostics_text = "", .snapshot = try record.save(a) });
    }
    try server.serve();
    return 0;
}

/// A wrong grant would fail each cell with an error that the person never sees.
fn checkGrants(a: A, io: Io, o: commands.RunOptions) !void {
    const cwd = Io.Dir.cwd();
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
            if (!started) (try std.Thread.spawn(.{}, work, .{s})).detach();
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
            if (!s.machine.stopping) s.keep(a, said.change) catch |err| {
                text = try std.fmt.allocPrint(a, "{s}\nblaze mcp: could not save the session: {t}", .{ text, err });
                failed = true;
            };
            try s.machine.finish(text, failed, said.change.did);
            try s.send();
        }
    }

    // Even a failed check can offer a fix. A directive or a crash consumes the old offer.
    fn keep(s: *Server, a: A, change: Change) !void {
        const snapshot = change.snapshot orelse return s.session.forget(a);
        try s.session.accept(.{ .status = 0, .diagnostics_text = "", .snapshot = snapshot });
    }

    const Said = struct { text: S, failed: bool, change: Change = .{} };

    fn cell(s: *Server, a: A, snapshot: S, code: S) !Said {
        const io = s.io;
        const env = try confined.environment(a);
        const room = try confined.scratch(a, io, &env);
        var there = true;
        defer if (there) Io.Dir.cwd().deleteTree(io, room) catch |err| std.debug.print("not removed: {s}: {t}\n", .{ room, err });
        const log = try Io.Dir.cwd().createFile(io, try std.fs.path.join(a, &.{ room, "said" }), .{ .read = true, .exclusive = true });
        defer log.close(io);
        const state = try Io.Dir.cwd().createFile(io, try std.fs.path.join(a, &.{ room, "state" }), .{ .read = true, .exclusive = true });
        defer state.close(io);
        var token: Token = undefined;
        try io.randomSecure(&token);
        // Only the open file is used, but Windows removes none that is open.
        if (!windows) {
            try Io.Dir.cwd().deleteTree(io, room);
            there = false;
        }
        var child = try std.process.spawn(io, .{
            .argv = s.argv,
            .stdin = .pipe,
            .stdout = .{ .file = state },
            .stderr = .{ .file = log },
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
                for ([_]S{ std.mem.asBytes(&sizes), &token, snapshot, code }) |part| s.leash.?.writeStreamingAll(io, part) catch break;
            }
        }
        const term = try child.wait(io);
        {
            s.lock.lockUncancelable(io);
            defer s.lock.unlock(io);
            s.stop();
        }
        var said = try explain(a, term, code, try readLog(a, io, log), try Io.Dir.cwd().realPathFileAlloc(io, ".", a), s.net);
        const len = try state.length(io);
        if (len != 0) {
            if (len > Change.limit) return error.SessionTooLarge;
            const bytes = try a.alloc(u8, @intCast(len));
            if (try state.readPositionalAll(io, bytes, 0) != bytes.len) return error.InvalidCell;
            said.change = try Change.read(a, bytes, token);
        } else if (!said.failed and !std.mem.startsWith(u8, trimmed(code), ":")) return error.InvalidCell;
        return said;
    }

    fn readLog(a: A, io: Io, log: Io.File) !S {
        var clip: words.Clip = .{};
        var buffer: [64 << 10]u8 = undefined;
        var at: u64 = 0;
        while (true) {
            const n = try log.readPositionalAll(io, &buffer, at);
            clip.add(buffer[0..n]);
            at += n;
            if (n != buffer.len) break;
        }
        return clip.text(a);
    }
};

fn explain(a: A, term: std.process.Child.Term, code: S, text: S, cwd: S, net: bool) !Server.Said {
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

// Keep the session out of the clipped log. A program that prints JSON to an
// inherited stream cannot publish a snapshot. Only the cell knows the token.
const Token = [16]u8;
const Change = struct {
    snapshot: ?S = null,
    did: []const behavior.Did = &.{},

    // The snapshot already contains a copy of the edits in its audit.
    const limit = 2 * (64 << 20) + 1 + 2 * @sizeOf(Token);

    fn write(change: Change, w: *Io.Writer, token: Token) !void {
        try w.writeAll(&token);
        try std.json.Stringify.value(change.did, .{}, w);
        try w.writeByte('\n');
        try w.writeAll(change.snapshot orelse return error.InvalidCell);
        try w.writeAll(&token);
        try w.flush();
    }

    fn read(a: A, bytes: S, token: Token) !Change {
        if (bytes.len < 2 * token.len or !std.mem.startsWith(u8, bytes, &token) or !std.mem.endsWith(u8, bytes, &token)) return error.InvalidCell;
        const data = bytes[token.len .. bytes.len - token.len];
        const end = std.mem.indexOfScalar(u8, data, '\n') orelse return error.InvalidCell;
        const snapshot = data[end + 1 ..];
        if (snapshot.len > 64 << 20) return error.SessionTooLarge;
        return .{ .snapshot = snapshot, .did = try std.json.parseFromSliceLeaky([]const behavior.Did, a, data[0..end], .{}) };
    }
};

/// The process of one cell.
fn one(a: A, io: Io, options: commands.RunOptions, stdout: *Io.Writer, stderr: *Io.Writer) !u8 {
    const stdin = Io.File.stdin();
    var buffer: [4096]u8 = undefined;
    var in = stdin.readerStreaming(io, &buffer);
    const sizes = [2]u64{ try in.interface.takeInt(u64, builtin.cpu.arch.endian()), try in.interface.takeInt(u64, builtin.cpu.arch.endian()) };
    if (sizes[0] > 64 << 20 or sizes[1] > mcp.limit) return error.InvalidCell;
    var token: Token = undefined;
    try in.interface.readSliceAll(&token);
    const snapshot = try in.interface.readAlloc(a, @intCast(sizes[0]));
    const code = try in.interface.readAlloc(a, @intCast(sizes[1]));
    (try std.Thread.spawn(.{}, follow, .{ io, stdin })).detach();
    const text = trimmed(code);
    if (std.mem.startsWith(u8, text, ":")) return repl.command(a, io, text, stderr, stderr);
    const result = engine.evaluate(a, io, .{ .text = text, .options = options, .snapshot = snapshot, .interactive = true }) catch |err| {
        try engine.refuse(stderr, err);
        return 2;
    };
    try stderr.writeAll(result.output);
    try stderr.writeAll(result.diagnostics_text);
    try stderr.flush();
    const change: Change = .{ .snapshot = result.snapshot, .did = result.did };
    try change.write(stdout, token);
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

test "mcp keeps edits and the next choice separate from program text" {
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const token: Token = @splat(7);
    const did = &[_]behavior.Did{.{ .name = "imports", .edit = "use m::Item;\n" }};
    const record: behavior.Record = .{ .pending = &.{.{ .text = "Item", .did = did }} };
    const change: Change = .{ .did = did, .snapshot = try record.save(a) };
    var out = Io.Writer.Allocating.init(a);
    try change.write(&out.writer, token);
    try t.expectError(error.InvalidCell, Change.read(a, out.written(), @splat(8)));
    try t.expectError(error.InvalidCell, Change.read(a, try std.mem.concat(a, u8, &.{ "[]\n", out.written() }), token));
    try t.expectError(error.InvalidCell, Change.read(a, out.written()[0 .. out.written().len - 1], token));
    const got = try Change.read(a, out.written(), token);
    try t.expectEqualStrings(did[0].edit, got.did[0].edit);
    var next = try behavior.Record.load(a, got.snapshot.?);
    try t.expectEqualStrings("Item", next.take("yes").?.text);
    try t.expect(next.take("yes") == null);
}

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
        const got = try explain(a, case[0], "1", case[1], "/w", false);
        try t.expectEqualStrings(case[2], got.text);
        try t.expectEqual(case[3], got.failed);
    }
}
