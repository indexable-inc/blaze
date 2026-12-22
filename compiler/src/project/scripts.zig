//! Outputs of build scripts that ran before, confined, and the macros of the plan.
const std = @import("std");
const host = @import("../rust/host/mod.zig");
const session = @import("../rust/session.zig");
const Unit = @import("../rust/package/mod.zig").Unit;
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;

/// Changes with what the store in `home` gives for one id, but not when it gives something for more of them: `Uses` tells that.
pub fn identity(a: A, io: Io, home: S) !S {
    return (try stored(a, io, home) orelse return "").makers(a);
}

fn stored(a: A, io: Io, home: S) !?host.images.Store {
    return host.images.Store.open(a, io, try std.fs.path.join(a, &.{ home, "host" }));
}

/// The programs of the store that a plan asked for. While they are the same, so are the outputs that it got.
pub const Uses = struct {
    programs: []const struct { id: [32]u8, by: ?host.images.Compiler } = &.{},
    /// Set when a program was there and its output was not: then any later run can bring it.
    unsettled: ?S = null,

    pub fn current(self: Uses, a: A, io: Io, home: S) !bool {
        return self.same(a, try stored(a, io, home) orelse return self.programs.len == 0);
    }

    fn same(self: Uses, a: A, store: host.images.Store) !bool {
        if (self.unsettled) |text| if (!std.mem.eql(u8, text, try store.readyText(a))) return false;
        for (self.programs) |p| if (!std.meta.eql(p.by, try store.compiled(a, p.id))) return false;
        return true;
    }
};

/// Reads outputs of earlier runs. It never compiles, and starts only macros, confined.
pub const Replay = struct {
    store: host.images.Store,
    cache: host.Cache,

    pub fn open(a: A, io: Io, home: S) !?Replay {
        const store = try host.images.Store.open(a, io, try std.fs.path.join(a, &.{ home, "host" })) orelse return null;
        return .{ .store = store, .cache = try store.cached(a, true) };
    }

    pub fn close(self: *Replay) void {
        self.cache.store.?.close(self.store.io);
    }

    pub fn outputs(self: *Replay, a: A, plan: *session.Session.Plan) !Uses {
        const Supply = struct {
            a: A,
            store: host.images.Store,

            pub fn image(s: @This(), units: []const Unit, index: usize, keys: []const [32]u8, _: []const ?host.Output) !?host.Image {
                return s.store.image(s.a, units, index, keys[index]);
            }

            pub fn refused(_: @This(), _: usize, err: anyerror) !void {
                if (err != error.MissingHostTranscript) return err;
            }
        };
        const found = try self.cache.collect(a, plan.units, plan.needed, Supply{ .a = a, .store = self.store });
        plan.scripts = found.outputs;
        const macros = try a.create(host.expander.Macros);
        macros.* = try .stored(a, self.store, self.cache.store.?, found.macros);
        plan.macros = macros;
        var programs: std.ArrayList(std.meta.Elem(@FieldType(Uses, "programs"))) = .empty;
        var unsettled = false;
        for (found.scripts, found.outputs) |script, output| if (script) |id| {
            const by = try self.store.compiled(a, id);
            try programs.append(a, .{ .id = id, .by = by });
            unsettled = unsettled or (by != null and output == null);
        };
        for (found.macros) |crate| if (crate) |digest| {
            const id = host.images.macroProgram(digest);
            try programs.append(a, .{ .id = id, .by = try self.store.compiled(a, id) });
        };
        return .{ .programs = programs.items, .unsettled = if (unsettled) try self.store.readyText(a) else null };
    }
};

test "project the library is read again only for programs that it asked for" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const native: [32]u8 = @splat(7);
    const store: host.images.Store = .{ .io = t.io, .home = home, .tools = "", .count = 3, .native = native };
    var later = store;
    later.count = 4;
    const Compiler = host.images.Compiler;
    const Program = std.meta.Elem(@FieldType(Uses, "programs"));
    const asked = [_]Program{ .{ .id = @splat(1), .by = .{ .native = native } }, .{ .id = @splat(2), .by = null } };
    const add = struct {
        fn add(mem: A, s: host.images.Store, id: [32]u8, by: Compiler) !void {
            const path = try s.program(mem, id, by);
            try Io.Dir.cwd().createDirPath(s.io, std.fs.path.dirname(path).?);
            try Io.Dir.cwd().writeFile(s.io, .{ .sub_path = path, .data = "" });
        }
    }.add;
    try add(a, store, @splat(1), .{ .native = native });
    const settled: Uses = .{ .programs = &asked };
    const waiting: Uses = .{ .programs = &asked, .unsettled = try store.readyText(a) };
    try t.expect(try settled.same(a, store) and try waiting.same(a, store));
    // Another crate's script has run.
    try add(a, store, @splat(3), .{ .native = native });
    try t.expectEqualStrings(try store.makers(a), try later.makers(a));
    try t.expect(try settled.same(a, later) and !try waiting.same(a, later));
    // One that the library waits for.
    try add(a, store, @splat(2), .{ .native = native });
    try t.expect(!try settled.same(a, later));
}
