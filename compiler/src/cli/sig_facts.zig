//! The same reachability query as world, seeded only with the requested function.
const std = @import("std");
const Worker = @import("../rust/session.zig").Database.Worker;
const Def = @import("../rust/ids.zig").Def;
const ty = @import("../rust/types/ty.zig");
const types = @import("../rust/types/mod.zig");
const world = @import("../rust/mono/effects/reach.zig");
const effect = @import("../rust/effect.zig");
const A = std.mem.Allocator;
const S = []const u8;
const Crate = @import("../rust/names/crate.zig").Crate;

fn collectTraits(a: A, defs: *std.ArrayList(Def), c: *const Crate) !void {
    for (c.rows.items(.kind), 0..) |kind, index| {
        if (kind != .trait or c.metadata.items[index].given == null) continue;
        try defs.append(a, try Def.init(c.options.id, @intCast(index)));
    }
}

/// Ask about the declaration under its own bounds. A conditional impl may
/// still apply to a particular instantiation when this proof fails.
pub fn traits(a: A, q: *Worker, d: Def) !?S {
    const c = q.db.crates[d.crate];
    if (c.options.edition != .blaze2027) return null;
    const blocked = c.metadata.items[d.index].no_given;
    var arena: std.heap.ArenaAllocator = .init(q.query_scratch orelse a);
    defer arena.deinit();
    const scratch = arena.allocator();
    var defs: std.ArrayList(Def) = .empty;
    try collectTraits(scratch, &defs, c);
    for (c.foreign.items) |item| {
        const lib = item orelse continue;
        if (c.sees(lib.options.id)) try collectTraits(scratch, &defs, lib);
    }
    if (defs.items.len == 0 and blocked.len == 0) return null;
    var local: ty.Types.Local = undefined;
    try local.init(scratch);
    const ts: ty.Types = .{ .global = q.types.global, .local = &local };
    const predicates = try q.predicates(d);
    const env = try scratch.alloc(ty.Arg, predicates.len);
    for (env, predicates) |*arg, pred| arg.* = .of(.ty, try types.fold.eraseFree(ts, pred));
    const bounds = try ts.list(env);
    const self = ty.Arg.of(.ty, try types.fold.eraseFree(ts, try q.typeOf(d)));
    var cache: types.solve.Cache = .{};
    var out: std.Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    var sep: S = "";
    for (defs.items) |tr| {
        const given = q.db.crates[tr.crate].metadata.items[tr.index].given.?;
        const g = try q.generics(tr);
        const args: []const ty.Arg = if (given == .compare) &.{ self, self } else &.{self};
        if (g.count() != args.len) return error.InvalidTraitArity;
        for (g.own) |param| if (param.sort != .ty) return error.InvalidTraitArity;
        var table: types.infer.Table = .init(scratch, ts, d.owner());
        table.erased = true;
        var solver = types.solve.Solver(*Worker).init(q, &table, &cache, bounds);
        const list = try ts.list(args);
        const goal = try solver.traitGoal(tr, list);
        const suffix: S = switch ((try solver.prove(goal)).status) {
            .yes => if (table.owed.items.len != 0) "?" else if (try solver.selectImpl(tr, list) != null) " (impl)" else " (fields)",
            .ambiguous, .overflow => "?",
            .no => continue,
        };
        try w.print("{s}{s}{s}", .{ sep, q.text(q.name(tr)), suffix });
        sep = ", ";
    }
    for (blocked) |name| {
        try w.print("{s}no({s})", .{ sep, c.text(name) });
        sep = ", ";
    }
    return if (sep.len == 0) null else out.written();
}

pub fn effects(a: A, q: *Worker, d: Def) !S {
    const f = q.node(d).item_fn;
    if (f.body == .none) {
        const foreign = if (q.parent(d)) |p| q.kind(p) == .foreign_mod else false;
        if (f.effects.start == f.effects.end) {
            if (!foreign) return row(a, .{ .bits = 0, .unknown = true });
        } else return row(a, .{ .bits = try @import("../rust/items/effects.zig").declared(q, d, foreign), .unknown = false });
    }

    const backing = q.query_scratch orelse a;
    var local: ty.Types.Local = undefined;
    try local.init(backing);
    defer local.deinit();
    var cache: types.solve.Cache = .{};
    const found = try world.signatureOf(backing, q, .{ .global = q.types.global, .local = &local }, &cache, try q.typeOf(d), d, null);
    return row(a, found);
}

fn row(a: A, sig: world.Signature) !S {
    var out: std.Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    try w.writeByte('{');
    var sep: S = "";
    for (std.enums.values(effect.Effect)) |e| {
        if (sig.bits & effect.bit(e) == 0) continue;
        try w.writeAll(sep);
        try w.writeAll(effect.word(e));
        sep = ", ";
    }
    if (sig.unknown) try w.print("{s}?", .{sep});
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
    try t.expectEqualStrings("{}", try row(a, .from(.{}, 0)));
    try t.expectEqualStrings("{?}", try row(a, .from(.{ .perhaps = world.all }, 0)));
    try t.expectEqualStrings("{alloc, io}", try row(a, .from(.{ .yes = world.bit(.network) | world.bit(.allocates) | world.bit(.files) }, 0)));
}
