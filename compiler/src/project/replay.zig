//! What the build scripts and macro crates of a plan left in a store. It compiles nothing, so the library can be read
//! with it: scripts.zig makes what is missing.
const std = @import("std");
const host = @import("../rust/host/mod.zig");
const front = @import("../rust/front.zig");
const below = @import("../rust/paths.zig").below;
const Unit = @import("../rust/package/mod.zig").Unit;
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;
const path = std.fs.path;

/// Changes with what the store in `home` gives for one id, but not when it gives something for more of them: `Uses`
/// tells that.
pub fn identity(a: A, io: Io, home: S) !S {
    return (try storeOf(a, io, home) orelse return "").makers(a);
}

fn storeOf(a: A, io: Io, home: S) !?host.images.Store {
    return host.images.Store.open(a, io, try path.join(a, &.{ home, "host" }));
}

/// The programs of the store that a plan asked for. While they are the same, so are the outputs that it got.
pub const Uses = struct {
    programs: []const struct {
        id: [32]u8,
        by: ?[32]u8,
        /// It is there, and what it said is not.
        without_output: bool = false,
        /// Its place in the plan.
        unit: u32 = 0,
    } = &.{},
    /// Set when a program was there and its output was not: then any later run can bring it.
    unsettled: ?S = null,

    pub fn current(self: Uses, a: A, io: Io, home: S) !bool {
        return self.same(a, try storeOf(a, io, home) orelse return self.programs.len == 0);
    }

    fn same(self: Uses, a: A, store: host.images.Store) !bool {
        if (self.unsettled) |text| if (!std.mem.eql(u8, text, try store.readyText(a))) return false;
        for (self.programs) |p| {
            if (!std.meta.eql(p.by, try store.compiled(a, p.id))) return false;
            // A script was named by what it asks its macros, as nothing had answered.
            if (p.by == null and try store.answers(a, p.id) != null) return false;
        }
        return true;
    }
};

/// A store with the directories that its scripts use.
pub const Place = struct {
    store: host.images.Store,
    records: Io.Dir,
    probes: Io.Dir,

    pub fn open(a: A, store: host.images.Store) !Place {
        const records = try Io.Dir.cwd().createDirPathOpen(
            store.io,
            try path.join(a, &.{ store.home, "records" }),
            .{},
        );
        errdefer records.close(store.io);
        return .{
            .store = store,
            .records = records,
            .probes = try Io.Dir.cwd().createDirPathOpen(store.io, try path.join(a, &.{ store.home, "probes" }), .{}),
        };
    }

    /// `corpus` is the store of published packages, and `base` the library.
    pub fn reruns(p: Place, a: A, corpus: host.images.Store, base: S) !*host.reruns.Reruns {
        const result = try a.create(host.reruns.Reruns);
        const src = try path.join(a, &.{ path.dirname(corpus.home) orelse return error.InvalidHostStore, "src" });
        const dir = try Io.Dir.cwd().createDirPathOpen(p.store.io, try path.join(a, &.{ p.store.home, "reruns" }), .{});
        result.* = .{
            .a = a,
            .io = p.store.io,
            .dir = dir,
            .published = try a.dupe(S, &.{ src, base }),
            .known = p.store.known,
        };
        return result;
    }

    pub fn close(p: Place) void {
        p.records.close(p.store.io);
        p.probes.close(p.store.io);
    }

    pub fn ofImage(p: Place, a: A) !@FieldType(host.Image, "place") {
        return .{ .worker = try p.store.tool(a, host.images.worker_name), .records = p.records, .probes = p.probes };
    }
};

/// Whether `unit` lies in the corpus of `store` or in the library in `base`.
pub fn isPublished(store: host.images.Store, base: S, unit: Unit) bool {
    const corpus = path.dirname(store.home) orelse return false;
    const file = below(corpus, unit.package.dir);
    return (file != null and below("src", file.?) != null) or below(base, unit.package.dir) != null;
}

pub fn homes(a: A, published: Place, own: ?Place) ![]const S {
    return if (own) |p| a.dupe(S, &.{ published.store.home, p.store.home }) else a.dupe(S, &.{published.store.home});
}

/// What runs the macros that `units` call. An answer holds the text of the crate that asked, so it lies where the
/// outputs of that crate do.
pub fn expanders(
    a: A,
    published: Place,
    own: ?Place,
    base: S,
    units: []const Unit,
    ids: []const ?[32]u8,
    why: []const S,
    given: ?*host.expander.Macros.Given,
) !*const host.expander.Macros {
    const shared = try a.create(host.expander.Macros);
    shared.* = try .stored(a, published.store, published.records, ids);
    shared.why = why;
    shared.given = given;
    const p = own orelse return shared;
    const mine = try a.alloc(bool, units.len);
    for (units, mine) |unit, *yes| yes.* = !isPublished(published.store, base, unit);
    const macros = try a.create(host.expander.Macros);
    macros.* = try .stored(a, p.store, p.records, ids);
    macros.why = why;
    macros.given = given;
    macros.published = published.store;
    shared.own = .{ .macros = macros, .units = mine };
    return shared;
}

/// Reads outputs of earlier runs. It starts only macros, confined.
pub const Replay = struct {
    store: host.images.Store,
    cache: host.Cache,

    pub fn open(a: A, io: Io, home: S, known: ?*host.known.Known) !?Replay {
        var store = try host.images.Store.open(a, io, try path.join(a, &.{ home, "host" })) orelse return null;
        if (store.library == null) try store.supply(a);
        store.known = known;
        return .{ .store = store, .cache = try store.cached(a, true) };
    }

    pub fn close(self: *Replay) void {
        self.cache.store.?.close(self.store.io);
    }

    pub fn place(self: *const Replay) Place {
        const records = self.cache.store.?;
        return .{ .store = self.store, .records = records, .probes = records };
    }

    /// Gives `plan` what the store has for it.
    pub fn outputs(self: *Replay, a: A, plan: *front.Plan) !Uses {
        const Supply = struct {
            a: A,
            store: host.images.Store,

            pub fn image(s: @This(), units: []const Unit, index: usize, before: host.Cache.Before) !?host.Image {
                return s.store.image(s.a, units, index, before.keys[index], before.outputs, .{});
            }

            pub fn answers(s: @This(), _: []const Unit, _: usize, asks: [32]u8, _: host.Cache.Before) !?[32]u8 {
                return s.store.answers(s.a, asks);
            }

            pub fn refused(_: @This(), _: usize, err: anyerror) !void {
                if (err != error.MissingHostTranscript) return err;
            }
        };
        const found = try self.cache.collect(a, plan.units, plan.needed, Supply{ .a = a, .store = self.store });
        plan.scripts = found.outputs;
        plan.macros = try expanders(a, self.place(), null, try front.pinned(a), plan.units, found.macros, &.{}, null);
        return self.used(a, found);
    }

    /// What the store had of the programs that a plan asked for.
    fn used(self: *const Replay, a: A, found: host.Cache.Collected) !Uses {
        var programs: std.ArrayList(std.meta.Elem(@FieldType(Uses, "programs"))) = .empty;
        var unsettled = false;
        for (found.scripts, found.outputs, 0..) |script, output, i| {
            if (script) |id| {
                const by = try self.store.compiled(a, id);
                const without_output = by != null and output == null;
                try programs.append(a, .{ .id = id, .by = by, .without_output = without_output, .unit = @intCast(i) });
                unsettled = unsettled or without_output;
            }
        }
        for (found.macros, 0..) |crate, i| {
            if (crate) |digest| {
                const id = host.images.macroProgram(digest);
                try programs.append(a, .{ .id = id, .by = try self.store.compiled(a, id), .unit = @intCast(i) });
            }
        }
        return .{ .programs = programs.items, .unsettled = if (unsettled) try self.store.readyText(a) else null };
    }
};

test "rust.check outputs lie with published sources only when the package is published" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = if (@import("builtin").os.tag == .windows) "C:\\h" else "/h";
    const store: host.images.Store = .{
        .io = t.io,
        .home = try path.join(a, &.{ root, "corpus", "host" }),
        .tools = "",
    };
    var unit: Unit = undefined;
    for ([_]struct { []const S, bool }{
        .{ &.{ root, "corpus", "src", "serde-1.0.0" }, true },
        .{ &.{ root, "library", "std" }, true },
        .{ &.{ root, "corpus", "out", "src", "serde-1.0.0" }, false },
        .{ &.{ root, "corpus-src", "x" }, false },
        .{ &.{ root, "app" }, false },
    }) |case| {
        unit.package.dir = try path.join(a, case[0]);
        try t.expectEqual(case[1], isPublished(store, try path.join(a, &.{ root, "library" }), unit));
    }
}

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
    const Program = std.meta.Elem(@FieldType(Uses, "programs"));
    const asked = [_]Program{ .{ .id = @splat(1), .by = native }, .{ .id = @splat(2), .by = null } };
    const add = struct {
        fn add(mem: A, s: host.images.Store, id: [32]u8, by: [32]u8) !void {
            const file = try s.program(mem, id, by);
            try Io.Dir.cwd().createDirPath(s.io, path.dirname(file).?);
            try Io.Dir.cwd().writeFile(s.io, .{ .sub_path = file, .data = "" });
        }
    }.add;
    try add(a, store, @splat(1), native);
    const settled: Uses = .{ .programs = &asked };
    const waiting: Uses = .{ .programs = &asked, .unsettled = try store.readyText(a) };
    try t.expect(try settled.same(a, store) and try waiting.same(a, store));
    // Another crate's script has run.
    try add(a, store, @splat(3), native);
    try t.expectEqualStrings(try store.makers(a), try later.makers(a));
    try t.expect(try settled.same(a, later) and !try waiting.same(a, later));
    // One that the library waits for.
    try add(a, store, @splat(2), native);
    try t.expect(!try settled.same(a, later));
}
