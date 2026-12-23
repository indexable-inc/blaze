//! The same reachability query as world, seeded only with the requested function.
const std = @import("std");
const Worker = @import("../rust/session.zig").Database.Worker;
const Def = @import("../rust/ids.zig").Def;
const ty = @import("../rust/types/ty.zig");
const types = @import("../rust/types/mod.zig");
const world = @import("../rust/world/effects.zig");
const symbols = @import("../rust/mono/effects/symbols.zig");
const effect = @import("../rust/effect.zig");
const A = std.mem.Allocator;
const S = []const u8;

pub fn effects(a: A, q: *Worker, d: Def) !S {
    const f = q.node(d).item_fn;
    if (f.body == .none) {
        const foreign = if (q.parent(d)) |p| q.kind(p) == .foreign_mod else false;
        if (f.effects.start == f.effects.end) {
            if (!foreign) return row(a, 0, true);
        } else return row(a, try @import("../rust/items/effects.zig").declared(q, d, foreign), false);
    }

    const backing = q.query_scratch orelse a;
    var arena: std.heap.ArenaAllocator = .init(backing);
    defer arena.deinit();
    var local: ty.Types.Local = undefined;
    try local.init(backing);
    defer local.deinit();
    var cache: types.solve.Cache = .{};
    var extra: effect.Row = 0;
    var ask: world.Effects = .{
        .a = arena.allocator(),
        .q = q,
        .ts = .{ .global = q.types.global, .local = &local },
        .cache = &cache,
        .keep = null,
        .signature = &extra,
    };
    const root = try ask.node(try q.typeOf(d), try ask.given(d));
    const found = (try ask.finish(backing))[@backingInt(root)];
    return reach(a, found, extra);
}

fn reach(a: A, found: world.Rows, extra: effect.Row) !S {
    var bits = extra;
    for (std.enums.values(symbols.Effect)) |e| {
        if (found.yes & world.bit(e) == 0) continue;
        bits |= effect.bit(switch (e) {
            .panics => .panic,
            .allocates => .alloc,
            .blocks => .block,
            .files, .network, .clock, .environment, .process, .random => .io,
            .abort => .diverge,
        });
    }
    return row(a, bits, found.perhaps != 0);
}

fn row(a: A, bits: effect.Row, unknown: bool) !S {
    var out: std.Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    try w.writeByte('{');
    var sep: S = "";
    for (std.enums.values(effect.Effect)) |e| {
        if (bits & effect.bit(e) == 0) continue;
        try w.writeAll(sep);
        try w.writeAll(effect.word(e));
        sep = ", ";
    }
    if (unknown) try w.print("{s}?", .{sep});
    try w.writeByte('}');
    return out.written();
}

pub fn layout(a: A, q: *Worker, d: Def) !S {
    var arena: std.heap.ArenaAllocator = .init(q.query_scratch orelse a);
    defer arena.deinit();
    const scratch = arena.allocator();
    var local: ty.Types.Local = undefined;
    try local.init(scratch);
    const ts: ty.Types = .{ .global = q.types.global, .local = &local };
    var cache: @import("../rust/layout/mod.zig").Cache(*Worker) = .{ .arena = scratch, .types = ts, .items = q };
    const bare = try types.fold.erase(ts, try q.typeOf(d));
    const l = cache.get(bare) catch |err| switch (err) {
        error.GapNonMonomorphicLayout, error.GapUnnormalizedAlias, error.GapUnknownMetadata, error.GapArrayLength => return "",
        else => return err,
    };
    if (l.metadata != .none) return "";
    return std.fmt.allocPrint(a, "size {d}, align {d}", .{ l.size, l.alignment });
}

test "rust.sig prints unique effects and distinguishes an unknown call from an empty row" {
    const t = std.testing;
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try t.expectEqualStrings("{}", try reach(a, .{}, 0));
    try t.expectEqualStrings("{?}", try reach(a, .{ .perhaps = world.all }, 0));
    try t.expectEqualStrings("{alloc, io}", try reach(a, .{ .yes = world.bit(.network) | world.bit(.allocates) | world.bit(.files) }, 0));
}
