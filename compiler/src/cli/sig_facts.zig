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

/// Ask about the declaration under its own bounds. A conditional impl may
/// still apply to a particular instantiation when this proof fails.
pub fn traits(a: A, q: *Worker, d: Def) !?S {
    const c = q.db.crates.unkept[d.crate];
    if (c.options.edition != .blaze2027) return null;
    const blocked = c.metadata.items[d.index].no_given;
    var arena: std.heap.ArenaAllocator = .init(q.query_scratch orelse a);
    defer arena.deinit();
    const scratch = arena.allocator();
    const defs = try c.givenTraits(scratch);
    if (defs.len == 0 and blocked.len == 0) return null;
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
    for (defs) |tr| {
        const given = q.db.crates.unkept[tr.crate].metadata.items[tr.index].given.?;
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

/// A declaration can have no body. Ask for the contextual impl under its
/// declared bounds, before any call has erased the distinction between inputs.
pub fn provider(a: A, q: *Worker, d: Def, sig: ty.Term) !?usize {
    const tr = q.lang(.drop_with) orelse return null;
    const list = q.types.items(q.types.get(sig).sig.tys);
    const result = list[list.len - 1].term();
    if (q.types.tag(result) != .adt) return null;
    const query = @import("../rust/types/query.zig");
    var impls = q.implsOf(d.owner(), tr, query.SelfKey.of(q.types, result));
    if (impls.next() == null) return null;
    var arena: std.heap.ArenaAllocator = .init(q.query_scratch orelse a);
    defer arena.deinit();
    const scratch = arena.allocator();
    var local: ty.Types.Local = undefined;
    try local.init(scratch);
    const ts: ty.Types = .{ .global = q.types.global, .local = &local };
    const predicates = try q.predicates(d);
    const env = try scratch.alloc(ty.Arg, predicates.len);
    for (env, predicates) |*arg, pred| arg.* = .of(.ty, try types.fold.eraseFree(ts, pred));
    var table: types.infer.Table = .init(scratch, ts, d.owner());
    table.erased = true;
    var cache: types.solve.Cache = .{};
    var solver = types.solve.Solver(*Worker).init(q, &table, &cache, try ts.list(env));
    const value = try types.fold.erase(ts, result);
    var found: ?usize = null;
    for (list[0 .. list.len - 1], 0..) |arg, i| {
        const input = try types.fold.erase(ts, arg.term());
        const args = try ts.list(&.{ .of(.ty, value), .of(.ty, input) });
        if (try solver.selectImpl(tr, args) == null) continue;
        if (found != null) return @import("../rust/flow/teardown.zig").brand(ts, q, d);
        found = i;
    }
    return found;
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
    const ts: ty.Types = .{ .global = q.types.global, .local = &local };
    const found = try world.signatureOf(backing, q, ts, &cache, try q.typeOf(d), d, null);
    var exits: std.Io.Writer.Allocating = .init(a);
    const show = @import("../rust/types/show.zig");
    for (found.exits, 0..) |x, i| {
        const w = &exits.writer;
        if (i != 0) try w.writeAll(", ");
        try w.writeAll(if (x.failure == null) "abandon " else "end ");
        if (x.name != .empty) try w.print("{s}: ", .{q.text(x.name)});
        try show.write(w, ts, q, x.value);
        if (x.failure) |failure| {
            try w.writeAll(" -> ");
            try show.write(w, ts, q, failure);
        }
    }
    return withExits(a, found, exits.written());
}

fn row(a: A, sig: world.Signature) !S {
    return withExits(a, sig, "");
}

fn withExits(a: A, sig: world.Signature, exits: S) !S {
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
    if (exits.len != 0) {
        try w.print("{s}{s}", .{ sep, exits });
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
    // The value of a variant is a constant to evaluate, and a field can have a type by projection.
    var table: types.infer.Table = .init(scratch, ts, d.owner());
    table.erased = true;
    var memo: types.solve.Cache = .{};
    const Solver = types.solve.Solver(*Worker);
    var solver = Solver.init(q, &table, &memo, .no_args);
    const Normal = struct {
        fn run(context: *anyopaque, t: ty.Term) anyerror!ty.Term {
            const s: *Solver = @ptrCast(@alignCast(context));
            var out = t;
            return if ((try s.normalize(&out)).status == .yes) out else error.GapUnnormalizedAlias;
        }
    };
    var cache: @import("../rust/layout/mod.zig").Cache(*Worker) = .{ .arena = scratch, .types = ts, .items = q, .normalizer = .{ .context = &solver, .run = Normal.run } };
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
    try t.expectEqualStrings("{io, end f: File -> Lost, abandon f: File, ?}", try withExits(a, .from(.{ .yes = world.bit(.files), .perhaps = world.bit(.clock) }, 0), "end f: File -> Lost, abandon f: File"));
}
