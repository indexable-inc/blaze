//! Patterns over unions: which member each one tests, and what earlier arms leave.
const std = @import("std");
const nesting = @import("../nesting.zig");
const IdMap = @import("../map.zig").Map;
const ty = @import("../types/ty.zig");
const hir = @import("hir.zig");
const typed = @import("typed.zig");
const unions = @import("../types/unions.zig");
const Arg = ty.Arg;

/// The member a pattern tests for. A plain binding tests nothing: it takes what is left.
pub fn tested(b: *const hir.Body, ts: ty.Types, t: *const typed.Typed, p: hir.Pat) ?unions.Selected {
    const i = @backingInt(p);
    const node = b.pats[i];
    if (i >= t.pat_derefs.len or (node == .bind and node.bind.sub == .none)) return null;
    const on = unions.projected(ts, t.pat_derefs[i]) orelse return null;
    return unions.position(ts, on, t.pat_ty[i]);
}

/// What the arms seen so far take from each union a match looks at. A binding in a later arm
/// has the type of the rest.
pub const Covered = struct {
    places: IdMap(Key, u32) = .empty,
    taken: IdMap(struct { place: u32, member: u32 }, void) = .empty,
    variants: IdMap(struct { place: u32, member: u32, variant: u32 }, void) = .empty,
    counts: IdMap(struct { place: u32, member: u32 }, usize) = .empty,

    const Key = struct { base: u32, variant: u32, field: u64 };
    const At = struct {
        place: u32 = 0,
        /// Nothing else in the arm can fail, so a match here takes the value.
        sole: bool,
        /// Inside `|`, where every alternative binds one type.
        alternative: bool = false,
        borrowed: bool = false,
    };

    pub fn arm(z: *Covered, c: anytype, a: hir.Arm) !void {
        try z.walk(c, a.pat, .{ .sole = a.guard == .none }, 0);
    }

    fn total(c: anytype, p: hir.Pat) bool {
        return @import("passes/patterns.zig").irrefutable(c.b, p, 0) catch false;
    }

    fn child(z: *Covered, c: anytype, at: At, variant: u32, field: u64, siblings: []const bool, i: usize) !At {
        const slot = try z.places.getOrPut(c.a, .{ .base = at.place, .variant = variant, .field = field });
        if (!slot.found_existing) slot.value_ptr.* = z.places.count();
        var out = at;
        out.place = slot.value_ptr.*;
        for (siblings, 0..) |passes, j| {
            if (i != j and !passes) {
                out.sole = false;
            }
        }
        return out;
    }

    fn walk(z: *Covered, c: anytype, p: hir.Pat, start: At, depth: u32) anyerror!void {
        if (depth > nesting.limit) return error.PatternDepth;
        const i = @backingInt(p);
        const node = c.b.pats[i];
        var at = start;
        at.borrowed = at.borrowed or
            c.pat_derefs[i].len > @intFromBool(unions.projected(c.ts, c.pat_derefs[i]) != null);
        const on = unions.projected(c.ts, c.pat_derefs[i]);
        if (on) |u| {
            const held = (unions.position(c.ts, u, c.pat_ty[i]) orelse return error.UnionPatternMember).index;
            if (at.sole) try z.take(c, p, at.place, held);
            at = try z.child(c, at, held, member_field, &.{}, 0);
        }
        switch (node) {
            .bind => |b| if (b.sub.unwrap()) |sub| try z.walk(c, sub, at, depth + 1) else {
                if (!at.alternative) try z.narrow(c, p, at);
            },
            .ref => |r| {
                at.borrowed = true;
                try z.walk(c, r.pat, at, depth + 1);
            },
            .or_ => |r| for (c.b.list(r)) |alternative| {
                var inner = at;
                inner.alternative = true;
                try z.walk(c, alternative, inner, depth + 1);
            },
            .tuple => |r| try z.children(c, at, 0, c.b.list(r), depth),
            .tuple_struct => |x| try z.children(c, at, c.pat_resolution[i].variant, c.b.list(x.elems), depth),
            .struct_ => |x| {
                const fields = c.b.list(x.fields);
                const passes = try c.a.alloc(bool, fields.len);
                for (fields, passes) |f, *pass| pass.* = total(c, f.pat);
                for (fields, 0..) |f, j|
                    try z.walk(
                        c,
                        f.pat,
                        try z.child(c, at, c.pat_resolution[i].variant, @backingInt(f.name), passes, j),
                        depth + 1,
                    );
            },
            .wild, .value, .range, .path, .slice, .rest, .deref, .box, .guard, .never, .err => {},
        }
    }

    // Beyond every declared field and tuple index.
    const member_field = std.math.maxInt(u64);

    fn children(z: *Covered, c: anytype, at: At, variant: u32, ps: []const hir.Pat, depth: u32) !void {
        const passes = try c.a.alloc(bool, ps.len);
        for (ps, passes) |p, *pass| pass.* = total(c, p);
        var after = false;
        for (ps, 0..) |p, i| {
            if (c.b.pats[@backingInt(p)] == .rest) {
                after = true;
                continue;
            }
            // A field counted from the end is its own place, which only loses narrowing.
            const field = if (after) (@as(u64, 1) << 40) + ps.len - i else (@as(u64, 1) << 32) + i;
            try z.walk(c, p, try z.child(c, at, variant, field, passes, i), depth + 1);
        }
    }

    fn take(z: *Covered, c: anytype, pat: hir.Pat, place: u32, held: u32) !void {
        var p = pat;
        const i = for (0..256) |_| switch (c.b.pats[@backingInt(p)]) {
            .bind => |b| p = b.sub.unwrap() orelse return,
            .path => if (c.pat_resolution[@backingInt(p)] == .variant) break @backingInt(p) else return,
            .tuple_struct => |x| {
                for (c.b.list(x.elems)) |e| if (!total(c, e)) return;
                break @backingInt(p);
            },
            .struct_ => |x| {
                for (c.b.list(x.fields)) |f| if (!total(c, f.pat)) return;
                break @backingInt(p);
            },
            else => return,
        } else return error.PatternDepth;
        const def = c.ts.field(c.pat_ty[i], .adt, .def);
        const adt = try c.q.adt(def);
        if (adt.kind == .enum_) {
            if (adt.flags.non_exhaustive and def.crate != c.b.owner.crate) return;
            if ((try z.variants.getOrPut(c.a, .{
                .place = place,
                .member = held,
                .variant = c.pat_resolution[i].variant,
            })).found_existing) {
                return;
            }
            const seen = try z.counts.getOrPutValue(c.a, .{ .place = place, .member = held }, 0);
            seen.value_ptr.* += 1;
            if (seen.value_ptr.* != adt.variants.len) return;
        }
        try z.taken.put(c.a, .{ .place = place, .member = held }, {});
    }

    fn narrow(z: *Covered, c: anytype, p: hir.Pat, at: At) !void {
        const i = @backingInt(p);
        const def = c.q.lang(.error_union) orelse return;
        // Binding a reference to a union can borrow the one member left instead.
        var on = c.pat_ty[i];
        var mode = c.pat_mode[i];
        var chain: std.ArrayList(ty.Term) = .empty;
        if (mode == .move) {
            while (c.ts.tag(on) == .ref) {
                const r = c.ts.get(on).ref;
                if (mode == .move or r.mutability == .not) mode = .{ .ref = r.mutability };
                try chain.append(c.a, on);
                on = c.table.shallow(r.ty);
            }
        }
        const all = unions.members(c.ts, def, on) orelse return;
        var left: [unions.capacity]Arg = undefined;
        var n: usize = 0;
        for (all, 0..) |arg, j| {
            if (!z.taken.contains(.{ .place = at.place, .member = @intCast(j) })) {
                left[n] = arg;
                n += 1;
            }
        }
        // No member left means an arm that cannot run: its type does not matter.
        if (n == all.len or n == 0) return;
        const by_ref = mode == .ref;
        // A smaller union is another value. Only one member can be borrowed in place.
        if (n > 1 and (by_ref or at.borrowed)) return;
        const rest = try unions.of(c.ts, def, left[0..n]);
        c.pat_derefs[i] = try std.mem.concat(c.a, ty.Term, &.{ c.pat_derefs[i], chain.items, &.{on} });
        c.pat_ty[i] = rest;
        c.pat_mode[i] = mode;
        c.local_ty[@backingInt(c.b.pats[i].bind.local)] = if (by_ref)
            try c.ts.make(.{ .ref = .{ .ty = rest, .region = .re_erased, .mutability = mode.ref } })
        else
            rest;
    }
};
