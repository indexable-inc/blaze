//! How the solver sees the witnesses that a `with` block puts in scope. `body/check/scope.zig` decides where they apply.
const std = @import("std");
const ty = @import("ty.zig");
const fold = @import("fold.zig");
const witness = @import("witness.zig");
const eq = @import("relate.zig").eq;
const Def = @import("../ids.zig").Def;
const T = ty.Term;

pub const Frame = struct { parent: ?*const Frame, witnesses: []const Def };

/// A solver that holds one bypasses its caches, so no replaced impl stays hidden.
pub const Trace = struct {
    a: std.mem.Allocator,
    frame: *const Frame,
    /// Types whose impls a witness replaced on the way to the last proof.
    found: std.ArrayList(struct { ty: T, witness: Def }) = .empty,

    /// The type to prove `tr` of instead, when a witness in scope covers it.
    pub fn replace(t: *Trace, s: anytype, tr: Def, subject: T) anyerror!?T {
        const q = s.q;
        if (q.kind(tr) != .trait) return null;
        const self = s.table.shallow(subject);
        const kind = s.ts.get(self);
        if (kind == .infer) return null;
        if (kind == .via and try witness.source(q, t.a, tr, kind.via.witness) == .witness) return null;
        const bare = try s.table.resolve(if (kind == .via) kind.via.ty else self);
        var over = try witness.above(q, t.a, tr);
        defer over.deinit(t.a);
        var frame: ?*const Frame = t.frame;
        while (frame) |f| : (frame = f.parent) for (f.witnesses) |w| for (witness.group(q, w)) |d| {
            if (!over.contains((try q.impl(d)).trait.?.def)) continue;
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            if (!try eq(s.table, (try header(q, s.table, d)).self, bare)) continue;
            try t.found.append(t.a, .{ .ty = try s.table.resolve(self), .witness = w });
            // A type takes one witness. `finish` reports the second.
            return if (kind == .via) null else try s.ts.make(.{ .via = .{ .ty = self, .witness = w } });
        };
        return null;
    }
};

/// The header of `d` with fresh arguments. Call it inside a snapshot.
pub fn header(q: anytype, table: anytype, d: Def) !struct { self: T, args: T } {
    const ts = table.ts;
    const g = try q.generics(d);
    const args = try table.a.alloc(ty.Arg, g.count());
    defer table.a.free(args);
    for (args, 0..) |*arg, i| {
        const sort = g.at(@intCast(i)).sort;
        arg.* = .of(sort, if (sort == .region) .re_erased else try table.fresh(sort, .general));
    }
    const list = try ts.list(args);
    const imp = try q.impl(d);
    return .{ .self = try fold.erase(ts, try fold.subst(ts, imp.self, list)), .args = try fold.erase(ts, try fold.subst(ts, imp.trait.?.args, list)) };
}
