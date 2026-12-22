//! `main` of a program: a function of no arguments that the runtime can call, whose result it can report. It can
//! be an import. E0601 (none), E0131, E0646, E0752, E0277 and E0580, in the order that rustc asks.
const std = @import("std");
const ids = @import("../ids.zig");
const query = @import("../types/query.zig");
const types = @import("../types/mod.zig");
const ty = @import("../types/ty.zig");
const reads = @import("../types/reads.zig");
const names = @import("../names/crate.zig");
const Def = ids.Def;
const hasAttribute = @import("data.zig").hasAttribute;
const propagate = @import("coherence.zig").propagate;

/// The function that the root of the crate calls `main`. It can be private.
pub fn find(q: anytype, root: *const names.Crate) !?Def {
    const found = root.table.resolve(root.table.root, .values, &.{try root.symbols.intern("main")}, .scope) orelse return null;
    if (found.unresolved != 0 or found.res != .def or q.kind(found.res.def) != .fn_) return null;
    return found.res.def;
}

/// A rule of the root module.
pub fn check(q: anytype, d: Def) query.Error!void {
    if (d.index != 0) return;
    const root = q.db.crates[d.crate];
    if (comptime @TypeOf(root) != *const names.Crate) return;
    if (!root.options.program or hasAttribute(q, d, .no_main)) return;
    // Any import can give another `main`.
    if (q.reads) |r| r.touch(reads.Ref.faulty);
    const main = (find(q, root) catch |err| return propagate(q, d, err)) orelse return q.fail(d, "E0601");
    // A name of another crate has no place in this one.
    const at = if (main.crate == d.crate) main else d;
    if (refusal(q, main, d.owner()) catch |err| return propagate(q, at, err)) |code| return q.fail(at, code);
}

/// A lifetime parameter is one of the binder, as one that an argument leaves out is.
fn named(q: anytype, d: Def) bool {
    const written = q.node(d).item_fn.generics;
    return written != .none and q.src(d, q.column(d, .place)).tree.as(.generics, written).params.len != 0;
}

/// Whether `program` can run `d`. The impls that count are those that `program` sees: `d` can be of a crate below it.
fn refusal(q: anytype, d: Def, program: ids.Crate) anyerror!?[]const u8 {
    const own = d.owner() == program;
    const signature = try q.signature(d);
    if (signature.is_async) return "E0752";
    const count = (try q.generics(d)).count();
    if (count != 0 or own and named(q, d)) return if (own) "E0131" else "E0580";
    if ((try q.predicates(d)).len != 0) return "E0646";
    if (hasAttribute(q, d, .track_caller)) return "`main` is `#[track_caller]`";
    const ts = q.types;
    const sig = ts.get(signature.sig).sig;
    const tys = ts.items(sig.tys);
    if (q.lang(.termination)) |tr| {
        const out = tys[tys.len - 1].term();
        var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse ts.allocator());
        defer arena.deinit();
        const a = arena.allocator();
        var local: ty.Types.Local = undefined;
        try local.init(a);
        const own_ts: ty.Types = .{ .global = ts.global, .local = &local };
        const goal = try own_ts.make(.{ .is_trait = .{ .regions = 0, .trait = tr, .args = try own_ts.list(&.{.of(.ty, try types.fold.erase(own_ts, out))}), .constness = .not, .polarity = .positive } });
        var table = types.infer.Table.init(a, own_ts, program);
        table.erased = true;
        const cache = try a.create(types.solve.Cache);
        cache.* = .{};
        var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, cache, .no_args);
        switch ((try solver.prove(goal)).status) {
            .yes => {},
            .no => return if (try @import("wf.zig").unexpanded(q, own_ts, goal)) error.GapUnexpandedMacro else "E0277",
            .ambiguous, .overflow => return error.GapMainResult,
        }
    }
    return if (tys.len != 1 or sig.abi != .empty or sig.flags.is_unsafe or sig.flags.variadic) "E0580" else null;
}
