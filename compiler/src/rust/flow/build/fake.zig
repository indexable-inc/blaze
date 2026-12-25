//! Loans that no reference holds: until the last test of an index, or the end of a guard, nobody
//! may change which value was tested. `drops` removes them after the borrow check.
const std = @import("std");
const hir = @import("../../body/hir.zig");
const g = @import("../graph.zig");

/// The places whose own value has to stay. What a place points at has a loan of its own.
pub const Fakes = struct {
    places: std.ArrayList(g.Place) = .empty,
    loans: std.ArrayList(g.Local) = .empty,

    /// The value at `p`, and each pointer on the way to it.
    pub fn add(f: *Fakes, s: anytype, p: g.Place) !void {
        try f.insert(s, p);
        try f.pointers(s, p);
    }

    pub fn pointers(f: *Fakes, s: anytype, p: g.Place) !void {
        var i = p.path.len;
        while (i > 0) {
            i -= 1;
            if (s.projections.items[p.path.start + i] != .deref) continue;
            try f.insert(s, .{ .local = p.local, .path = .{ .start = p.path.start, .len = i } });
        }
    }

    fn insert(f: *Fakes, s: anytype, p: g.Place) !void {
        const steps = s.projections.items[p.path.start..][0..p.path.len];
        // Nobody can change what is behind a shared reference, and a raw pointer has no loans.
        var t = s.locals.items[@backingInt(p.local)].ty;
        for (steps) |step| {
            if (step == .deref) switch (s.ts.get(t)) {
                .ref => |r| if (r.mutability == .not) return,
                .ptr => return,
                else => {},
            };
            t = try g.stepType(s.ts, t, step);
        }
        next: for (f.places.items) |q| {
            if (q.local != p.local or q.path.len != p.path.len) continue;
            for (s.projections.items[q.path.start..][0..q.path.len], steps) |x, y| {
                if (!std.meta.eql(x, y)) continue :next;
            }
            return;
        }
        try f.places.append(s.a, p);
    }

    pub fn take(f: *Fakes, s: anytype, o: hir.Origin) !void {
        f.loans.clearRetainingCapacity();
        for (f.places.items) |p| {
            const t = try g.placeType(s.ts, s.locals.items, s.projections.items, p);
            // It is gone before codegen, so it needs no storage.
            const l = try s.local(
                try s.ts.make(.{ .ref = .{ .region = .re_erased, .ty = t, .mutability = .not } }),
                true,
                .empty,
                o,
            );
            try s.assign(.of(l), .{ .ref = .{ .region = .erased, .kind = .fake, .place = p } }, o);
            try f.loans.append(s.a, l);
        }
    }

    pub fn release(f: *const Fakes, s: anytype, cause: enum { index, match_guard }, o: hir.Origin) !void {
        for (f.loans.items) |l| try s.emit(.{ .fake_read = .{ .cause = switch (cause) {
            .index => .index,
            .match_guard => .match_guard,
        }, .place = .of(l) } }, o);
    }
};

/// For `root[index]`: a slice's length was tested for each index inside `root`, and evaluating
/// the next index must not put another slice there.
pub fn indexed(s: anytype, root: g.Place, index: hir.Expr, o: hir.Origin) !Fakes {
    var out: Fakes = .{};
    switch (s.h.exprs[@backingInt(index)]) {
        .lit, .path, .local => return out,
        else => {},
    }
    var t = s.locals.items[@backingInt(root.local)].ty;
    var i: u32 = 0;
    while (i < root.path.len) : (i += 1) {
        const step = s.projections.items[root.path.start + i];
        if (step == .index and s.ts.tag(t) == .slice) {
            try out.pointers(s, .{ .local = root.local, .path = .{ .start = root.path.start, .len = i } });
        }
        t = try g.stepType(s.ts, t, step);
    }
    try out.take(s, o);
    return out;
}
