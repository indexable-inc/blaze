const std = @import("std");
const engine = @import("cell.zig");
const behavior = @import("behavior.zig");
const store = @import("repl_store.zig");
const Input = @import("repl_input.zig").Input;
const common = @import("../fast/command.zig");
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;
const heap = std.heap;
const mem = std.mem;

pub const flag_usage =
    "[--session NAME] [--limit SECONDS] [--behavior NAME=VALUE] [--json] [--grant net | audio | fs=ro:PATH | fs=rw:PATH | env=NAME]";
pub const usage = "blaze repl " ++ flag_usage ++ " | blaze repl --launchers DIR";
const help =
    \\Enter statements and an optional expression. Use rN for result N and undo() to go back. Open delimiters continue a cell.
    \\behavior  behavior.question  behavior.question = ask
    \\project.packages()  page(&r1, 10)
    \\project.check().where(.code == "E0507")
    \\project.check().fix()  project.fix("job.rs:12", "a")
    \\project.rename("crate::old", "new")  append .write() to apply a private function rename
    \\project.build()  project.test()  project.sig("path")
    \\PACKAGE::FUNCTION()  PACKAGE  commands().where(.name == "demo::read")
    \\call PACKAGE.FUNCTION [arguments]
    \\:help  :help PREFIX  :complete PREFIX  :sig PATH  :quit
    \\
;

pub const Session = struct {
    disk: ?store.Store,
    runtime: engine.Runtime = .{},

    snapshot: S,
    memory: std.ArrayList(u8) = .empty,

    pub fn evaluate(self: *Session, a: A, io: Io, cell: engine.Cell) !engine.Result {
        var next = cell;
        next.snapshot = self.snapshot;
        if (self.disk) |*disk| {
            if (!self.runtime.replay) {
                if (@import("live_server.zig").submit(a, io, disk.dir, next)) |result| return result else |err| {
                    if (err != error.LiveUnavailable) return err;
                    self.runtime.replay = true;
                }
            }
        }
        next.runtime = &self.runtime;
        return engine.evaluate(a, io, next);
    }

    pub fn open(a: A, io: Io, name: ?S) !Session {
        var disk = if (name) |n| try store.open(a, io, n) else return .{ .disk = null, .snapshot = "" };
        errdefer disk.close();
        return .{ .snapshot = try disk.load(), .disk = disk };
    }

    pub fn close(self: *Session) void {
        self.runtime.deinit();
        if (self.disk) |*d| d.close();
        self.memory.deinit(heap.page_allocator);
    }

    pub fn forget(self: *Session, a: A) !void {
        const next = try engine.forget(a, self.snapshot);
        if (!common.eq(next, self.snapshot)) {
            try self.accept(.{ .snapshot = next, .status = 0, .diagnostics_text = "" });
        }
    }

    pub fn accept(self: *Session, result: engine.Result) !void {
        const snapshot = result.snapshot orelse return;
        if (common.eq(self.snapshot, snapshot)) return;
        try self.memory.ensureTotalCapacity(heap.page_allocator, snapshot.len);
        if (self.disk) |*d| try d.save(snapshot);
        self.memory.clearRetainingCapacity();
        self.memory.appendSliceAssumeCapacity(snapshot);
        self.snapshot = self.memory.items;
    }
};

pub fn command(a: A, io: Io, line: S, out: *Io.Writer, err: *Io.Writer) !u8 {
    if (common.eq(line, ":help")) {
        try out.writeAll(help);
        return 0;
    }
    inline for (.{ ":complete ", ":help " }) |verb| {
        if (mem.cutPrefix(u8, line, verb)) |raw| {
            const prefix = mem.trim(u8, raw, " \t");
            var rows: @import("../project/rows.zig").Rows = .{ .a = a };
            const status = try @import("call.zig").collect(a, io, err, &rows, prefix);
            for (rows.items.items) |row| {
                if (!mem.startsWith(u8, row.crate, prefix)) continue;
                if (comptime mem.eql(u8, verb, ":complete ")) {
                    try out.print("{s}\n", .{row.crate});
                } else {
                    try out.print("{s}({s})  {s}  {s}\n", .{ row.crate, row.file, row.code, row.message });
                }
            }
            return status;
        }
    }
    if (mem.cutPrefix(u8, line, ":sig ")) |path| {
        return @import("sig_cmd.zig").run(a, io, &.{mem.trim(u8, path, " \t")}, out, err);
    }
    try err.writeAll("unknown REPL command. Use :help, :sig PATH or :quit\n");
    return 2;
}

pub const emit = @import("render.zig").emit;

pub fn directive(a: A, io: Io, session: *Session, line: S, json: bool, out: *Io.Writer, err: *Io.Writer) !u8 {
    try session.forget(a);
    if (common.eq(line, ":quit")) return 0;
    if (!json) return command(a, io, line, out, err);
    var output = Io.Writer.Allocating.init(a);
    var messages = Io.Writer.Allocating.init(a);
    const status = try command(a, io, line, &output.writer, &messages.writer);
    return emit(
        .{ .status = status, .output = output.written(), .diagnostics_text = messages.written() },
        true,
        out,
        err,
    );
}

pub const Flags = struct {
    session: ?S = null,
    seconds: ?u32 = null,
    grants: []const S = &.{},
    behaviors: []const S = &.{},
    json: bool = false,

    pub fn parse(a: A, args: []const S) !?Flags {
        var flags: Flags = .{};
        var grants: std.ArrayList(S) = .empty;
        var behaviors: std.ArrayList(S) = .empty;
        var i: usize = 0;
        while (i < args.len) {
            if (common.eq(args[i], "--json") and !flags.json) {
                flags.json = true;
                i += 1;
                continue;
            }
            if (i + 1 == args.len) return null;
            if (common.eq(args[i], "--session") and flags.session == null) {
                flags.session = args[i + 1];
            } else if (common.eq(args[i], "--limit") and flags.seconds == null) {
                const seconds = std.fmt.parseInt(u32, args[i + 1], 10) catch return null;
                if (seconds == 0 or seconds > std.math.maxInt(u32) / 1000) return null;
                flags.seconds = seconds;
            } else if (common.eq(args[i], "--behavior")) {
                const spec = args[i + 1];
                if (!behavior.valid(spec)) {
                    return common.diagnose("invalid --behavior {s}. {s}", .{ spec, behavior.usage });
                }
                try behaviors.append(a, spec);
            } else if (common.eq(args[i], "--grant")) {
                try grants.appendSlice(a, args[i..][0..2]);
            } else return null;
            i += 2;
        }
        flags.grants = grants.items;
        flags.behaviors = behaviors.items;
        return flags;
    }
};

pub fn run(a: A, io: Io, args: []const S, out: *Io.Writer, err: *Io.Writer) !u8 {
    if (args.len == 2 and common.eq(args[0], "--launchers")) {
        const members = try @import("command_index.zig").members(a, io);
        const n = try @import("launchers.zig").write(a, io, members, args[1]);
        try out.print("Wrote {d} launchers\n", .{n});
        return 0;
    }
    const given = try @import("eval_cmd.zig").parseFlags(a, args) orelse
        return common.diagnose("usage: " ++ usage, .{});
    const flags = given.flags;
    var session = try Session.open(a, io, flags.session);
    defer session.close();
    var input = try Input.init(io, a);
    var behaviors = flags.behaviors;
    var status: u8 = 0;
    while (true) {
        try out.flush();
        try err.flush();
        var arena = heap.ArenaAllocator.init(heap.page_allocator);
        defer arena.deinit();
        const temp = arena.allocator();
        const line = mem.trim(u8, try input.next(temp) orelse break, " \t\r\n");
        if (line.len == 0) continue;
        if (line[0] == ':') {
            const code = try directive(temp, io, &session, line, flags.json, out, err);
            if (common.eq(line, ":quit")) break;
            status = code;
            continue;
        }
        const result = session.evaluate(temp, io, .{
            .text = line,
            .options = given.options,
            .seconds = flags.seconds orelse 60,
            .interactive = true,
            .json = flags.json,
            .behaviors = behaviors,
        }) catch |failure| {
            try session.forget(temp);
            var message = Io.Writer.Allocating.init(temp);
            try engine.refuse(&message.writer, failure);
            status = try emit(.{ .status = 2, .diagnostics_text = message.written() }, flags.json, out, err);
            continue;
        };
        behaviors = &.{};
        status = try emit(result, flags.json, out, err);
        try session.accept(result);
    }
    return status;
}

test "repl accepts only published snapshots across cell arenas" {
    const t = std.testing;
    var session = try Session.open(t.allocator, t.io, null);
    defer session.close();
    var data = [_]u8{ 1, 2 };
    try session.accept(.{ .snapshot = &data, .status = 0, .diagnostics_text = "" });
    data[0] = 3;
    try session.accept(.{ .status = 1, .diagnostics_text = "failed" });
    try t.expectEqualSlices(u8, &.{ 1, 2 }, session.snapshot);
}

test "repl accepts behavior overrides and explicit grants" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const flags = (try Flags.parse(a, &.{ "--json", "--session", "notes", "--behavior", "wrap=off" })).?;
    try t.expect(flags.json);
    try t.expectEqualStrings("notes", flags.session.?);
    try t.expectEqualStrings("wrap=off", flags.behaviors[0]);
    try t.expectEqual(0, flags.grants.len);
    try t.expectEqualStrings("net", (try Flags.parse(a, &.{ "--grant", "net" })).?.grants[1]);
    try t.expect(try Flags.parse(a, &.{"--behavior"}) == null);
}

test "repl JSON reports edits separately and omits private session data" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out = Io.Writer.Allocating.init(a);
    var err = Io.Writer.Allocating.init(a);
    const status = try emit(.{
        .status = 0,
        .output = "42\n",
        .diagnostics_text = "",
        .snapshot = "private",
        .did = &.{.{ .name = "question", .edit = "read()?" }},
    }, true, &out.writer, &err.writer);
    try t.expectEqual(0, status);
    try t.expectEqual(0, err.written().len);
    const reply = try std.json.parseFromSliceLeaky(struct {
        status: u8,
        output: S,
        diagnostics: S,
        did: []const struct { name: S, edit: S },
    }, a, out.written(), .{});
    try t.expectEqualStrings("42\n", reply.output);
    try t.expectEqualStrings("question", reply.did[0].name);
    try t.expectEqualStrings("read()?", reply.did[0].edit);
}
