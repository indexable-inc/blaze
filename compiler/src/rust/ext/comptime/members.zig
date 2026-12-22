//! A body checks an `inline for` once. The type of its binding and the type of
//! `x.[f]` are two parameters of the body, numbered after the owner's own. A
//! goal that no bound proves for them must hold for every member.
const std = @import("std");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const hir = @import("../../body/hir.zig");
const ids = @import("../../ids.zig");
const query = @import("../../items/query.zig");
const solver = @import("../../types/solve/root.zig");
const T = ty.Term;

pub const Loop = struct {
    unroll: *const hir.Unroll,
    origin: hir.Origin,
    /// Can mention the parameters of the loops around this one.
    container: T,
    /// The types of the binding and of the place it selects.
    key: T,
    value: T,
};
/// Lives in the inference table, which every solver of a body already has.
pub const Loops = struct {
    /// Outer loops precede inner ones.
    items: std.ArrayList(Loop) = .empty,
    /// The furthest member at which a goal failed since the last one that held:
    /// a method probe asks about receivers that no member could have.
    culprit: ?struct { loop: hir.Origin, index: u32, field: ids.Symbol, ty: T } = null,

    pub fn find(l: *const Loops, key: T) ?*const Loop {
        for (l.items.items) |*loop| if (loop.key == key) return loop;
        return null;
    }
    pub fn owns(l: *const Loops, t: T) bool {
        for (l.items.items) |loop| if (loop.key == t or loop.value == t) return true;
        return false;
    }
};

pub const Params = struct { key: T, value: T };
pub fn params(ts: ty.Types, base: u32, index: u32) !Params {
    const at = try std.math.add(u32, base, try std.math.mul(u32, index, 2));
    return .{ .key = try ts.make(.{ .param = .{ .index = at, .name = .empty } }), .value = try ts.make(.{ .param = .{ .index = at + 1, .name = .empty } }) };
}

const Mentions = struct {
    ts: ty.Types,
    loop: Params,
    found: bool = false,
    pub fn visit(m: *Mentions, t: T) anyerror!T {
        if (m.found or !m.ts.flags(t).has_param) return t;
        if (t == m.loop.key or t == m.loop.value) {
            m.found = true;
            return t;
        }
        return fold.mapChildren(m.ts, t, m);
    }
};
pub fn mentions(ts: ty.Types, t: T, loop: Params) !bool {
    if (!ts.flags(t).has_param) return false;
    var m: Mentions = .{ .ts = ts, .loop = loop };
    _ = try m.visit(t);
    return m.found;
}

pub fn assign(ts: ty.Types, t: T, loop: Params, to: Params) !T {
    if (!ts.flags(t).has_param) return t;
    return fold.replaceFree(ts, try fold.replaceFree(ts, t, loop.key, .of(.ty, to.key)), loop.value, .of(.ty, to.value));
}

/// Fields of a struct or tuple, in declaration order.
pub const Fields = struct {
    container: T,
    kind: union(enum) { tuple: ty.List, struct_: struct { fields: []const ids.Def, args: ty.List } },

    pub fn of(ts: ty.Types, q: anytype, container: T) !?Fields {
        return switch (ts.get(container)) {
            .tuple => |t| .{ .container = container, .kind = .{ .tuple = t.elems } },
            .adt => |x| blk: {
                const adt = try q.adt(x.def);
                break :blk if (adt.kind != .struct_) null else .{ .container = container, .kind = .{ .struct_ = .{ .fields = adt.variants[0].fields, .args = x.args } } };
            },
            else => null,
        };
    }
    pub fn count(f: Fields, ts: ty.Types) u32 {
        return @intCast(switch (f.kind) {
            .tuple => |elems| ts.items(elems).len,
            .struct_ => |s| s.fields.len,
        });
    }
    pub fn name(f: Fields, q: anytype, i: u32) !ids.Symbol {
        if (comptime !@hasField(std.meta.Child(@TypeOf(q)), "db")) return error.MemberFacts;
        var digits: [10]u8 = undefined;
        return switch (f.kind) {
            .tuple => try q.db.symbols.intern(std.fmt.bufPrint(&digits, "{d}", .{i}) catch return error.MemberCount),
            .struct_ => |s| q.name(s.fields[i]),
        };
    }
    pub fn at(f: Fields, ts: ty.Types, q: anytype, i: u32) !Params {
        const def = q.lang(.field_representing_type) orelse return error.MissingFieldType;
        const zero = try number(ts, 0);
        return .{
            .key = try ts.make(.{ .adt = .{ .def = def, .args = try ts.list(&.{ .of(.ty, f.container), .of(.const_, zero), .of(.const_, try number(ts, i)) }) } }),
            .value = switch (f.kind) {
                .tuple => |elems| ts.items(elems)[i].term(),
                .struct_ => |s| try fold.erase(ts, try fold.subst(ts, try q.typeOf(s.fields[i]), s.args)),
            },
        };
    }
};
fn number(ts: ty.Types, n: u32) !T {
    return ts.make(.{ .ct_int = .{ .ty = .prim(.u32), .w0 = n, .w1 = 0, .w2 = 0, .w3 = 0 } });
}

/// Whether code that names no field may read and write all of them.
/// Null while the type is open.
pub fn reflectable(ts: ty.Types, q: anytype, t: T) !?bool {
    if (comptime !@hasDecl(std.meta.Child(@TypeOf(q)), "attrs")) return error.MemberFacts;
    switch (ts.get(t)) {
        .tuple => return true,
        .adt => |x| {
            const adt = try q.adt(x.def);
            // A reference to a packed field can be unaligned.
            if (adt.kind != .struct_ or adt.repr.pack != null) return false;
            if ((try @import("../effects/row.zig").attributes(q, x.def)).contains(.reflect)) return true;
            for (adt.variants[0].fields) |f| if (q.row(f).vis != .public) return false;
            return true;
        },
        .param, .placeholder, .alias, .infer => return null,
        else => return false,
    }
}

/// Proves a goal for each member in one table, so that a variable gets one
/// value for all of them. Null when the goal concerns no loop.
pub fn prove(s: anytype, input: T) anyerror!?solver.Result {
    const loops = &s.table.loops;
    const g = try s.table.resolve(input);
    if (!s.ts.flags(g).has_param) return null;
    // A container can depend on an outer member that the goal does not name.
    var need: u64 = 0;
    const items = loops.items.items;
    if (items.len > 64) return error.GapLoopCount;
    var k = items.len;
    var first: ?usize = null;
    while (k > 0) {
        k -= 1;
        const own: Params = .{ .key = items[k].key, .value = items[k].value };
        var used = try mentions(s.ts, g, own);
        for (items[k + 1 ..], k + 1..) |inner, j| {
            if (used) break;
            used = need >> @intCast(j) & 1 != 0 and try mentions(s.ts, inner.container, own);
        }
        if (!used) continue;
        need |= @as(u64, 1) << @intCast(k);
        first = k;
    }
    const at = first orelse return null;
    // The answer belongs to this body's loops, not to the parameters.
    s.closure_reads +%= 1;
    const loop = items[at];
    var container = try s.table.resolve(loop.container);
    const normal = try s.normalize(&container);
    if (normal.status != .yes) return normal;
    const fields = try Fields.of(s.ts, s.q, s.table.shallow(container)) orelse return null;
    const saved = try s.table.a.alloc(T, items.len - at - 1);
    defer s.table.a.free(saved);
    for (saved, items[at + 1 ..]) |*old, inner| old.* = inner.container;
    defer for (saved, items[at + 1 ..]) |old, *inner| {
        inner.container = old;
    };
    const own: Params = .{ .key = loop.key, .value = loop.value };
    const snap = s.table.snapshot();
    var held = false;
    defer if (held) s.table.commit(snap) else s.table.rollback(snap);
    for (0..fields.count(s.ts)) |i| {
        const member = try fields.at(s.ts, s.q, @intCast(i));
        for (saved, items[at + 1 ..]) |old, *inner| inner.container = try assign(s.ts, old, own, member);
        const result = try s.prove(try assign(s.ts, g, own, member));
        if (result.status == .yes) continue;
        if (result.status == .no and (if (loops.culprit) |c| c.index < i else true)) loops.culprit = .{ .loop = loop.origin, .index = @intCast(i), .field = try fields.name(s.q, @intCast(i)), .ty = member.value };
        return .{ .status = result.status, .failed = if (result.status == .no) input else null };
    }
    held = true;
    loops.culprit = null;
    return solver.yes;
}
