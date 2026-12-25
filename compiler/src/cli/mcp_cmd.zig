//! `blaze mcp`: the REPL for a model, over stdin and stdout. See packages/site-web/guides/repl.md. This process keeps
//! the session and talks. Each cell runs in a process of its own, `blaze mcp --cell`, so that neither a crash nor what
//! a test prints reaches the protocol, and so that a cell can be stopped. That process ends itself and its group when
//! its stdin ends, so it also goes when this one is killed.
const std = @import("std");
const builtin = @import("builtin");
const mcp = @import("mcp.zig");
const words = @import("mcp_text.zig");
const repl = @import("repl_cmd.zig");
const behavior = @import("behavior.zig");
const engine = @import("cell.zig");
const events = @import("../project/events.zig");
const eval_cmd = @import("eval_cmd.zig");
const common = @import("../fast/command.zig");
const confined = @import("../project/confined.zig");
const commands = @import("../project/commands.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const transport = @import("live_server.zig");
const supported = @import("live_runtime.zig").supported;
const debug = std.debug;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const process = std.process;
const windows = builtin.os.tag == .windows;

pub const usage =
    "blaze mcp [--session NAME] [--behavior NAME=VALUE] [--grant net | audio | fs=ro:PATH | fs=rw:PATH | env=NAME] [--limit SECONDS]  (serves the REPL to an agent over stdin and stdout)";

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
        const seconds = fmt.parseInt(u32, pair[1], 10) catch 0;
        if (limit != null or seconds == 0) {
            return common.diagnose("--limit takes one whole number of seconds, 1 or more", .{});
        }
        limit = seconds;
    }
    const given = try eval_cmd.parseFlags(a, rest.items) orelse return common.diagnose("usage: " ++ usage, .{});
    if (given.flags.json) return common.diagnose("usage: " ++ usage, .{});
    if (inner) return one(a, io, given.options, stdout, stderr);
    try checkGrants(a, io, given.options);
    var named: std.ArrayList(S) = .empty;
    for (given.flags.grants, 0..) |word, at| if (at % 2 == 1) try named.append(a, word);
    var server: Server = .{
        .io = io,
        .machine = .init(heap.smp_allocator, .{
            .version = @import("sources").version,
            .description = try words.describe(a, limit orelse 60, named.items),
            .writes = given.options.write.len != 0,
            .net = given.options.net,
        }),
        .limit = limit orelse 60,
        .argv = try mem.concat(
            a,
            S,
            &.{ &.{ try process.executablePathAlloc(io, a), "mcp", "--cell" }, given.flags.grants },
        ),
        .session = repl.Session.open(a, io, given.flags.session) catch |err|
            return if (err == error.SessionBusy)
                common.diagnose(
                    "another process writes to session {s}: close it or name another",
                    .{given.flags.session.?},
                )
            else
                err,
    };
    if (given.flags.behaviors.len != 0) {
        var record = try behavior.Record.load(a, server.session.snapshot);
        for (given.flags.behaviors) |spec| if (!record.set(spec)) return error.InvalidBehavior;
        try server.session.accept(.{ .status = 0, .diagnostics_text = "", .snapshot = try record.save(a) });
    }
    const env = try confined.environment(a);
    const private = if (supported and server.session.disk == null) try confined.scratch(a, io, &env) else null;
    defer if (private) |path|
        Io.Dir.cwd().deleteTree(io, path) catch |err| debug.print("could not remove {s} ({t})\n", .{ path, err });
    if (supported) {
        server.endpoint = if (server.session.disk) |disk| try disk.dir.realPathFileAlloc(io, ".", a) else private.?;
    }
    defer if (private) |path|
        stopPrivate(a, io, path) catch |err| debug.print("live session shutdown failed ({t})\n", .{err});
    try server.serve();
    return 0;
}

fn stopPrivate(a: A, io: Io, path: S) !void {
    const dir = try Io.Dir.openDirAbsolute(io, path, .{});
    defer dir.close(io);
    try transport.stop(a, io, dir);
}

/// A wrong grant would fail each cell with an error that the person never sees.
fn checkGrants(a: A, io: Io, o: commands.RunOptions) !void {
    const cwd = Io.Dir.cwd();
    const env = try confined.environment(a);
    for (o.env) |name| {
        if (env.get(name) == null) {
            return common.diagnose("cannot grant env={s}: blaze was started without this variable", .{name});
        }
    }
    for ([_][]const S{ o.read, o.write }) |paths| {
        for (paths) |path| {
            const real = cwd.realPathFileAlloc(io, path, a) catch |err|
                return common.diagnose("cannot grant {s}: {t}", .{ path, err });
            if (paths.ptr != o.write.ptr) continue;
            // There lie the programs of the next cells.
            const own = cwd.realPathFileAlloc(
                io,
                try fs.path.join(a, &.{ try commands.userHome(), ".blaze" }),
                a,
            ) catch |err| if (err == error.FileNotFound) continue else return err;
            confined.checkWrite(own, real, builtin.os.tag == .macos) catch
                return common.diagnose(
                    "cannot grant writes to {s}, because a cell could then change {s} and with it its own rights",
                    .{ path, own },
                );
        }
    }
}

const Server = struct {
    io: Io,
    machine: mcp.Machine,
    session: repl.Session,
    argv: []const S,
    endpoint: S = "",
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
            const n = Io.File.stdin().readStreaming(s.io, &.{&buffer}) catch |err|
                if (err == error.EndOfStream) break else return err;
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
            debug.print("blaze mcp: {t}\n", .{err});
            process.exit(1);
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
            var arena: heap.ArenaAllocator = .init(heap.page_allocator);
            defer arena.deinit();
            const a = arena.allocator();
            const said = s.cell(a, snapshot, call.code) catch |err|
                Said{ .text = try fmt.allocPrint(a, "blaze mcp: {t}", .{err}), .failed = true };
            s.lock.lockUncancelable(s.io);
            var text = said.text;
            var failed = said.failed;
            if (!s.machine.stopping) s.keep(a, said.change) catch |err| {
                text = try fmt.allocPrint(a, "{s}\nblaze mcp: could not save the session: {t}", .{ text, err });
                failed = true;
            };
            try s.machine.finish(text, failed, said.change.did, said.change.sample);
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
        var env = try confined.environment(a);
        // A cell that is stopped does not remove its own folders, so they are all in this one.
        const room = try confined.scratch(a, io, &env);
        defer Io.Dir.cwd().deleteTree(io, room) catch |err| debug.print("not removed: {s}: {t}\n", .{ room, err });
        if (s.endpoint.len == 0) for (confined.temps) |name| try env.put(name, room);
        const log_path = try fs.path.join(a, &.{ room, "said" });
        const log = try Io.Dir.cwd().createFile(io, log_path, .{ .read = true, .exclusive = true });
        defer log.close(io);
        const state_path = try fs.path.join(a, &.{ room, "state" });
        const state = try Io.Dir.cwd().createFile(io, state_path, .{ .read = true, .exclusive = true });
        defer state.close(io);
        // Keep the scratch directory for the child, but hide the open files by path.
        if (!windows) {
            try Io.Dir.cwd().deleteFile(io, log_path);
            try Io.Dir.cwd().deleteFile(io, state_path);
        }
        var token: Token = undefined;
        try io.randomSecure(&token);
        var child = try process.spawn(io, .{
            .argv = s.argv,
            .stdin = .pipe,
            .stdout = .{ .file = state },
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
                var sizes: [4]u64 = .{ snapshot.len, code.len, s.endpoint.len, s.limit };
                // It reads all of this before it does anything else. When it cannot, its end says more than this error.
                for ([_]S{ mem.asBytes(&sizes), &token, snapshot, code, s.endpoint }) |part| {
                    s.leash.?.writeStreamingAll(io, part) catch break;
                }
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
        var said = try explain(a, try term, watch.why, try readLog(a, io, log));
        const len = try state.length(io);
        if (len != 0) {
            if (len > Change.limit) return error.SessionTooLarge;
            const bytes = try a.alloc(u8, @intCast(len));
            if (try state.readPositionalAll(io, bytes, 0) != bytes.len) return error.InvalidCell;
            said.change = try Change.read(a, bytes, token);
        } else if (!said.failed and !mem.startsWith(u8, trimmed(code), ":")) return error.InvalidCell;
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
            const pause: Io.Timeout = .{ .duration = .{
                .raw = .fromNanoseconds(@max(1, @min(left, 100 * std.time.ns_per_ms))),
                .clock = .awake,
            } };
            if (w.ended.waitTimeout(io, pause)) |_| return else |err| switch (err) {
                error.Timeout => {},
                error.Canceled => return,
            }
            w.why = if (start.untilNow(io, .awake).nanoseconds >= last)
                .{ .seconds = w.server.limit }
            else if ((w.log.length(io) catch 0) > most_output)
                .output
            else
                continue;
            w.server.lock.lockUncancelable(io);
            defer w.server.lock.unlock(io);
            return w.server.stop();
        }
    }
};

fn explain(a: A, term: process.Child.Term, stopped: ?Stop, text: S) !Server.Said {
    if (!term.success()) {
        if (stopped) |why| {
            const cause = switch (why) {
                .seconds => |n| try fmt.allocPrint(
                    a,
                    "blaze: this cell was stopped after {d} s, the limit for one cell. Do less in one cell. Only the person can allow more, when they start it: blaze mcp --limit SECONDS",
                    .{n},
                ),
                .output => "blaze: this cell was stopped because it printed more than 64 MiB.",
            };
            const printed = if (text.len == 0) "It had printed nothing." else "What it printed until then is above.";
            return .{
                .text = try fmt.allocPrint(a, "{s}{s}{s}\n{s}", .{
                    text,
                    if (text.len == 0 or mem.endsWith(u8, text, "\n")) "" else "\n",
                    cause,
                    printed,
                }),
                .failed = true,
            };
        }
    }
    const end: S = switch (term) {
        // 128 and more: a signal ended the program, and it had no chance to say so.
        .exited => |status| if (status == 0 or (status < 128 and text.len != 0))
            ""
        else if (status < 128)
            try fmt.allocPrint(a, "exit status {d}", .{status})
        else
            try fmt.allocPrint(a, "the program was ended by signal {d}", .{status - 128}),
        .signal, .stopped => |signal| try fmt.allocPrint(
            a,
            "the compiler was ended by signal {d}",
            .{@backingInt(signal)},
        ),
        .unknown => |status| try fmt.allocPrint(a, "the compiler ended with {d}", .{status}),
    };
    const failed = !term.success();
    const all = try mem.concat(a, u8, &.{ text, end });
    // Some clients take no empty text.
    return .{ .text = if (all.len == 0) "(no output)" else all, .failed = failed };
}

fn trimmed(code: S) S {
    return mem.trim(u8, code, " \t\r\n");
}

// Keep the session out of the clipped log. A program that prints JSON to an
// inherited stream cannot publish a snapshot. Only the cell knows the token.
const Token = [16]u8;
const Change = struct {
    snapshot: ?S = null,
    did: []const behavior.Did = &.{},
    sample: ?events.Sample = null,

    // The snapshot already contains a copy of the edits in its audit.
    const limit = 2 * (64 << 20) + most_output + 2 + 2 * @sizeOf(Token);

    fn write(change: Change, w: *Io.Writer, token: Token) !void {
        try w.writeAll(&token);
        try std.json.Stringify.value(change.did, .{}, w);
        try w.writeByte('\n');
        if (change.sample) |value| try events.write(w, value, false);
        try w.writeByte('\n');
        try w.writeAll(change.snapshot orelse return error.InvalidCell);
        try w.writeAll(&token);
        try w.flush();
    }

    fn read(a: A, bytes: S, token: Token) !Change {
        if (bytes.len < 2 * token.len or !mem.startsWith(u8, bytes, &token) or !mem.endsWith(u8, bytes, &token)) {
            return error.InvalidCell;
        }
        const data = bytes[token.len .. bytes.len - token.len];
        const end = mem.indexOfScalar(u8, data, '\n') orelse return error.InvalidCell;
        const rest = data[end + 1 ..];
        const split = mem.indexOfScalar(u8, rest, '\n') orelse return error.InvalidCell;
        const snapshot = rest[split + 1 ..];
        if (snapshot.len > 64 << 20) return error.SessionTooLarge;
        return .{
            .snapshot = snapshot,
            .did = try std.json.parseFromSliceLeaky([]const behavior.Did, a, data[0..end], .{}),
            .sample = if (split == 0) null else try events.sample(a, rest[0..split]),
        };
    }
};

/// The process of one cell.
fn one(a: A, io: Io, options: commands.RunOptions, stdout: *Io.Writer, stderr: *Io.Writer) !u8 {
    const stdin = Io.File.stdin();
    var buffer: [4096]u8 = undefined;
    var in = stdin.readerStreaming(io, &buffer);
    const sizes = [2]u64{
        try in.interface.takeInt(u64, builtin.cpu.arch.endian()),
        try in.interface.takeInt(u64, builtin.cpu.arch.endian()),
    };
    if (sizes[0] > 64 << 20 or sizes[1] > mcp.limit) return error.InvalidCell;
    const dir_len = try in.interface.takeInt(u64, builtin.cpu.arch.endian());
    const seconds = try in.interface.takeInt(u64, builtin.cpu.arch.endian());
    if (dir_len > fs.max_path_bytes or seconds == 0 or seconds > std.math.maxInt(u32)) return error.InvalidCell;
    var token: Token = undefined;
    try in.interface.readSliceAll(&token);
    const snapshot = try in.interface.readAlloc(a, @intCast(sizes[0]));
    const code = try in.interface.readAlloc(a, @intCast(sizes[1]));
    const endpoint = try in.interface.readAlloc(a, @intCast(dir_len));
    (try std.Thread.spawn(.{}, follow, .{ io, stdin })).detach();
    const text = trimmed(code);
    if (mem.startsWith(u8, text, ":")) return repl.command(a, io, text, stderr, stderr);
    // The server watches stderr for output. Stdout carries only the session.
    var run_options = options;
    run_options.output = Io.File.stderr();
    var view: @import("render.zig").Agent = .{};
    const request: engine.Cell = .{
        .text = text,
        .options = run_options,
        .snapshot = snapshot,
        .interactive = true,
        .seconds = @intCast(seconds),
        .stream_stdout = true,
        .stream_writer = stderr,
        .stream_view = &view,
    };
    const result = submit(a, io, endpoint, request) catch |err| {
        try engine.refuse(stderr, err);
        return 2;
    };
    try view.show(result, stderr);
    try view.end(stderr);
    try stderr.flush();
    const change: Change = .{
        .snapshot = result.snapshot,
        .did = result.did,
        .sample = @import("render.zig").resultSample(result),
    };
    try change.write(stdout, token);
    return result.status;
}

fn submit(a: A, io: Io, endpoint: S, request: engine.Cell) !engine.Result {
    if (supported and endpoint.len != 0) {
        const dir = try Io.Dir.openDirAbsolute(io, endpoint, .{});
        defer dir.close(io);
        if (transport.submit(a, io, dir, request)) |result| {
            return result;
        } else |err| if (err != error.LiveUnavailable) {
            return err;
        }
    }
    var runtime: engine.Runtime = .{ .replay = true };
    defer runtime.deinit();
    var legacy = request;
    legacy.runtime = &runtime;
    return engine.evaluate(a, io, legacy);
}

/// Ends this process, and with it the program that it runs, when the server lets go.
fn follow(io: Io, stdin: Io.File) void {
    var byte: [1]u8 = undefined;
    _ = stdin.readStreaming(io, &.{&byte}) catch {};
    // The group that the server made for it. There is none when someone tries `--cell` by hand.
    if (!windows) _ = std.c.kill(-std.c.getpid(), .KILL);
    process.exit(1);
}

const t = std.testing;

test "mcp keeps edits and the next choice separate from program text" {
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const token: Token = @splat(7);
    const did = &[_]behavior.Did{.{ .name = "imports", .edit = "use m::Item;\n" }};
    const record: behavior.Record = .{ .pending = &.{.{ .text = "Item", .did = did }} };
    const change: Change = .{
        .did = did,
        .snapshot = try record.save(a),
        .sample = .{ .List = .{ .len = 1, .items = &.{.{ .Number = "42" }} } },
    };
    var out = Io.Writer.Allocating.init(a);
    try change.write(&out.writer, token);
    try t.expectError(error.InvalidCell, Change.read(a, out.written(), @splat(8)));
    try t.expectError(error.InvalidCell, Change.read(a, try mem.concat(a, u8, &.{ "[]\n", out.written() }), token));
    try t.expectError(error.InvalidCell, Change.read(a, out.written()[0 .. out.written().len - 1], token));
    const got = try Change.read(a, out.written(), token);
    try t.expectEqualStrings("42", got.sample.?.List.items[0].Number);
    try t.expectEqualStrings(did[0].edit, got.did[0].edit);
    var next = try behavior.Record.load(a, got.snapshot.?);
    try t.expectEqualStrings("Item", next.take("yes").?.text);
    try t.expect(next.take("yes") == null);
}

test "mcp the end of a cell is told when its output does not tell it" {
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]struct { process.Child.Term, S, S, bool }{
        .{ .{ .exited = 0 }, "42\n", "42\n", false },
        .{ .{ .exited = 0 }, "", "(no output)", false },
        .{ .{ .exited = 1 }, "error\n", "error\n", true },
        .{ .{ .exited = 3 }, "", "exit status 3", true },
        .{ .{ .exited = 139 }, "x\n", "x\nthe program was ended by signal 11", true },
        .{ .{ .unknown = 9 }, "", "the compiler ended with 9", true },
    }) |case| {
        const got = try explain(a, case[0], null, case[1]);
        try t.expectEqualStrings(case[2], got.text);
        try t.expectEqual(case[3], got.failed);
    }
    const killed: process.Child.Term = if (windows) .{ .exited = 1 } else .{ .signal = .KILL };
    try t.expect(mem.startsWith(
        u8,
        (try explain(a, killed, .{ .seconds = 60 }, "row")).text,
        "row\nblaze: this cell was stopped after 60 s",
    ));
    try t.expect(mem.endsWith(u8, (try explain(a, killed, .output, "")).text, "It had printed nothing."));
    // It ended by itself just before.
    try t.expectEqualStrings("42\n", (try explain(a, .{ .exited = 0 }, .{ .seconds = 60 }, "42\n")).text);
}
