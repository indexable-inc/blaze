const std = @import("std");
const engine = @import("cell.zig");
const store = @import("repl_store.zig");
const Input = @import("repl_input.zig").Input;
const common = @import("../fast/command.zig");
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;

pub const usage = "blaze repl [--session NAME]";
const help =
    \\Enter one expression, item, or literal binding per cell. Open delimiters continue a cell.
    \\project.check().where(.code == "E0507")
    \\project.check().fix()  project.fix("job.rs:12", "a")
    \\project.build()  project.test()  project.sig("path")
    \\:help  :sig PATH  :quit
    \\
;

pub const Session = struct {
    disk: ?store.Store,
    snapshot: S,
    memory: std.ArrayList(u8) = .empty,

    pub fn open(a: A, io: Io, name: ?S) !Session {
        var disk = if (name) |n| try store.open(a, io, n) else return .{ .disk = null, .snapshot = "" };
        errdefer disk.close();
        return .{ .snapshot = try disk.load(), .disk = disk };
    }

    pub fn close(self: *Session) void {
        if (self.disk) |*d| d.close();
        self.memory.deinit(std.heap.page_allocator);
    }

    pub fn accept(self: *Session, result: engine.Result) !void {
        const snapshot = result.snapshot orelse return;
        try self.memory.ensureTotalCapacity(std.heap.page_allocator, snapshot.len);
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
    if (std.mem.cutPrefix(u8, line, ":sig ")) |path| return @import("sig_cmd.zig").run(a, io, &.{std.mem.trim(u8, path, " \t")}, out, err);
    try err.writeAll("unknown REPL command. Use :help, :sig PATH or :quit\n");
    return 2;
}

pub const Flags = struct {
    session: ?S = null,
    grants: []const S = &.{},

    pub fn parse(a: A, args: []const S, eval: bool) !?Flags {
        var flags: Flags = .{};
        var grants: std.ArrayList(S) = .empty;
        var i: usize = 0;
        while (i < args.len) : (i += 2) {
            if (i + 1 == args.len) return null;
            if (common.eq(args[i], "--session") and flags.session == null) {
                flags.session = args[i + 1];
            } else if (eval and common.eq(args[i], "--grant")) {
                try grants.appendSlice(a, args[i..][0..2]);
            } else return null;
        }
        flags.grants = grants.items;
        return flags;
    }
};

pub fn run(a: A, io: Io, args: []const S, out: *Io.Writer, err: *Io.Writer) !u8 {
    const flags = try Flags.parse(a, args, false) orelse return common.diagnose("usage: " ++ usage, .{});
    var session = try Session.open(a, io, flags.session);
    defer session.close();
    var input = try Input.init(io, a);
    var status: u8 = 0;
    while (true) {
        try out.flush();
        try err.flush();
        var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer arena.deinit();
        const temp = arena.allocator();
        const line = std.mem.trim(u8, try input.next(temp) orelse break, " \t\r\n");
        if (line.len == 0) continue;
        if (common.eq(line, ":quit")) break;
        if (line[0] == ':') {
            status = try command(temp, io, line, out, err);
            continue;
        }
        const result = engine.evaluate(temp, io, .{ .text = line, .options = .{ .build = .{} }, .snapshot = session.snapshot, .interactive = true }) catch |failure| {
            try err.print("blaze repl: {t}\n", .{failure});
            status = 2;
            continue;
        };
        try out.writeAll(result.output);
        try err.writeAll(result.diagnostics_text);
        try session.accept(result);
        status = result.status;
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
