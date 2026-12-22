//! Relations commit inference only on success. Callers discharge returned
//! outlives and normalization obligations in the surrounding environment.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ty = @import("ty.zig");
const fold = @import("fold.zig");
const infer = @import("infer.zig");
const Table = infer.Table;
const Term = ty.Term;
const Bounds = std.ArrayList(ty.Pred);
pub const Error = infer.Error || error{ RelationOverflow, HigherRankedSubtype, MissingAdtVariance, EscapingAliasBinder };

pub fn eq(table: *Table, a: Term, b: Term) Error!bool {
    if (a == b) return true;
    return transaction(table, a, b, null);
}

pub fn subtype(table: *Table, a: Term, b: Term, bounds: *Bounds) Error!bool {
    return transaction(table, a, b, bounds);
}

fn transaction(table: *Table, a: Term, b: Term, bounds: ?*Bounds) Error!bool {
    const snap = table.snapshot();
    const len = if (bounds) |out| out.items.len else 0;
    var success = false;
    defer {
        if (success) {
            table.commit(snap);
        } else {
            table.rollback(snap);
            if (bounds) |out| out.shrinkRetainingCapacity(len);
        }
    }
    success = try relate(table, a, b, bounds, 0);
    return success;
}

fn variable(tag: ty.Tag) bool {
    return tag == .infer or tag == .ct_infer or tag == .re_infer;
}

fn relate(table: *Table, left: Term, right: Term, bounds: ?*Bounds, depth: u32) Error!bool {
    if (left == right) return true;
    if (depth >= 256) return error.RelationOverflow;
    const ts = table.ts;
    const a = table.shallow(left);
    const b = table.shallow(right);
    if (a == b or a == Term.err or b == Term.err) return true;
    const tag = ts.tag(a);
    if (variable(tag) or variable(ts.tag(b))) {
        table.bind(a, b) catch |err| {
            if (infer.mismatch(err)) return false;
            return err;
        };
        return true;
    }
    if (tag != ts.tag(b)) return false;
    const x = ts.get(a);
    const y = ts.get(b);
    if (bounds) |out| switch (x) {
        .ref => |p| {
            const q = y.ref;
            if (p.mutability != q.mutability) return false;
            try outlives(table, out, p.region, q.region);
            return relate(table, p.ty, q.ty, if (p.mutability == .mut) null else out, depth + 1);
        },
        .dynamic => |p| {
            const q = y.dynamic;
            if (p.regions != q.regions) return false;
            try outlives(table, out, p.region, q.region);
            return relate(table, p.preds, q.preds, null, depth + 1);
        },
        .ptr => |p| {
            if (p.mutability != y.ptr.mutability) return false;
            return relate(table, p.ty, y.ptr.ty, if (p.mutability == .mut) null else out, depth + 1);
        },
        .fn_ptr => |p| {
            const q = y.fn_ptr;
            if (p.regions != q.regions) return error.HigherRankedSubtype;
            const f = ts.get(p.sig).sig;
            const g = ts.get(q.sig).sig;
            if (f.abi != g.abi or !std.meta.eql(f.flags, g.flags)) return false;
            const args = ts.items(f.tys);
            const other = ts.items(g.tys);
            if (args.len != other.len) return false;
            for (args, other, 0..) |arg, arg2, i| {
                const input = i + 1 < args.len;
                const from = if (input) arg2 else arg;
                const to = if (input) arg else arg2;
                if (!try relate(table, from.term(), to.term(), out, depth + 1)) return false;
            }
            return true;
        },
        .adt => |p| {
            if (p.def != y.adt.def) return false;
            if (ts.flags(p.args).has_region or ts.flags(y.adt.args).has_region) {
                if (try eq(table, p.args, y.adt.args)) return true;
                return error.MissingAdtVariance;
            }
        },
        else => {},
    };
    // Reflection keeps the equality traversal exhaustive when terms gain fields.
    const covariant = switch (tag) {
        .list, .tuple, .array, .slice => bounds,
        else => null,
    };
    switch (x) {
        .prim => return false,
        .list => |args| {
            if (args.len != y.list.len) return false;
            for (args, y.list) |u, v| {
                if (u.sort != v.sort or !try relate(table, u.term(), v.term(), covariant, depth + 1)) return false;
            }
        },
        inline else => |p, k| {
            const q = @field(y, @tagName(k));
            inline for (comptime std.meta.fieldNames(@TypeOf(p))) |name| {
                const u = @field(p, name);
                const v = @field(q, name);
                if (@TypeOf(u) == Term) {
                    if (!try relate(table, u, v, covariant, depth + 1)) return false;
                } else if (@TypeOf(u) == ty.Arg) {
                    if (u.sort != v.sort or !try relate(table, u.term(), v.term(), null, depth + 1)) return false;
                } else if (!std.meta.eql(u, v)) return false;
            }
        },
    }
    return true;
}

fn outlives(table: *Table, out: *Bounds, a: Term, b: Term) !void {
    if (a == b) return;
    if (table.ts.flags(a).outer != 0 or table.ts.flags(b).outer != 0) return error.HigherRankedSubtype;
    try out.append(table.a, try table.ts.make(.{ .outlives_region = .{ .regions = 0, .a = a, .b = b } }));
}

/// Body coercion sites, where no region is left, bound ones included. Reify only when the function identities disagree.
pub fn lub(table: *Table, q: anytype, left: Term, right: Term) anyerror!?Term {
    const snap = table.snapshot();
    errdefer table.rollback(snap);
    const result = try join(table, q, left, right);
    if (result != null) table.commit(snap) else table.rollback(snap);
    return result;
}

fn join(table: *Table, q: anytype, left: Term, right: Term) anyerror!?Term {
    const ts = table.ts;
    const a = try fold.erase(ts, try table.resolve(left));
    const b = try fold.erase(ts, try table.resolve(right));
    if (a == Term.never or a == Term.err) return b;
    if (b == Term.never or b == Term.err) return a;
    if (try eq(table, a, b)) return try table.resolve(a);
    const x = ts.get(a);
    const y = ts.get(b);
    if (x == .ref and y == .ref) {
        const mutability: ty.Mutability = if (x.ref.mutability == y.ref.mutability) x.ref.mutability else .not;
        const elem = try joinPointees(table, x.ref.ty, y.ref.ty) orelse return null;
        return try ts.make(.{ .ref = .{ .region = .re_erased, .ty = elem, .mutability = mutability } });
    }
    const f = try reify(ts, q, a) orelse return null;
    const g = try reify(ts, q, b) orelse return null;
    if (f.regions != g.regions) return error.HigherRankedCoercion;
    const unsafe_ = ts.get(f.sig).sig.flags.is_unsafe or ts.get(g.sig).sig.flags.is_unsafe;
    const first = try pointer(ts, f, unsafe_);
    const second = try pointer(ts, g, unsafe_);
    if (!try eq(table, first, second)) return null;
    return try table.resolve(first);
}

fn joinPointees(table: *Table, a: Term, b: Term) anyerror!?Term {
    if (try eq(table, a, b)) return try table.resolve(a);
    const ts = table.ts;
    const u = switch (ts.get(a)) {
        inline .slice, .array => |x| x.elem,
        else => return null,
    };
    const v = switch (ts.get(b)) {
        inline .slice, .array => |x| x.elem,
        else => return null,
    };
    if (!try eq(table, u, v)) return null;
    return try ts.make(.{ .slice = .{ .elem = try table.resolve(u) } });
}

const Function = struct { sig: Term, regions: u32 };

fn reify(ts: ty.Types, q: anytype, t: Term) !?Function {
    switch (ts.get(t)) {
        .fn_ptr => |p| return .{ .sig = p.sig, .regions = p.regions },
        .fn_def => |p| {
            const s = try q.signature(p.def);
            return .{ .sig = try fold.erase(ts, try fold.subst(ts, s.sig, p.args)), .regions = s.regions };
        },
        else => return null,
    }
}

fn pointer(ts: ty.Types, f: Function, unsafe_: bool) !Term {
    var s = ts.get(f.sig).sig;
    s.flags.is_unsafe = unsafe_;
    return ts.make(.{ .fn_ptr = .{ .regions = f.regions, .sig = try ts.make(.{ .sig = s }) } });
}

pub const Deferred = struct { alias: Term, target: Term };

/// Break a potential occurs cycle through aliases. The replacement must
/// later equal the normalized alias, even if the variable is already bound.
pub fn generalize(table: *Table, t: Term, obligations: *std.ArrayList(Deferred)) Error!Term {
    const snap = table.snapshot();
    const len = obligations.items.len;
    errdefer {
        table.rollback(snap);
        obligations.shrinkRetainingCapacity(len);
    }
    var ctx: Generalizer = .{ .table = table, .out = obligations };
    defer ctx.seen.deinit(table.a);
    const result = try ctx.visit(try table.resolve(t));
    table.commit(snap);
    return result;
}

const Generalizer = struct {
    table: *Table,
    out: *std.ArrayList(Deferred),
    small: [8]struct { Term, Term } = undefined,
    used: usize = 0,
    seen: IdMap(Term, Term) = .empty,
    depth: u32 = 0,

    pub fn visit(self: *Generalizer, t: Term) Error!Term {
        const ts = self.table.ts;
        const flags = ts.flags(t);
        if (!flags.has_alias) return t;
        for (self.small[0..self.used]) |pair| if (pair[0] == t) return pair[1];
        if (self.seen.get(t)) |v| return v;
        if (self.depth >= 256) return error.RelationOverflow;
        self.depth += 1;
        defer self.depth -= 1;
        const result = switch (ts.tag(t)) {
            .alias, .ct_unevaluated => |tag| blk: {
                if (flags.outer != 0) return error.EscapingAliasBinder;
                const target = try self.table.fresh(if (tag == .alias) .ty else .const_, .general);
                try self.out.append(self.table.a, .{ .alias = t, .target = target });
                break :blk target;
            },
            else => try fold.mapChildren(ts, t, self),
        };
        if (self.used < self.small.len) {
            self.small[self.used] = .{ t, result };
            self.used += 1;
        } else try self.seen.put(self.table.a, t, result);
        return result;
    }
};

test "rust.types relations rollback, region variance, function joins and alias obligations" {
    const testing = std.testing;
    const a = testing.allocator;
    const global = try a.create(ty.Global);
    defer a.destroy(global);
    try global.init(a);
    defer global.deinit();
    const local = try a.create(ty.Types.Local);
    defer a.destroy(local);
    try local.init(a);
    defer local.deinit();
    const ts: ty.Types = .{ .global = global, .local = local };
    var table = Table.init(a, ts);
    defer table.deinit();

    const v = try table.fresh(.ty, .general);
    const left = try ts.list(&.{ .of(.ty, v), .of(.ty, .bool) });
    const right = try ts.list(&.{ .of(.ty, .i32), .of(.ty, .unit) });
    try testing.expect(!try eq(&table, left, right));
    try testing.expectEqual(v, table.shallow(v));

    var bounds: Bounds = .empty;
    defer bounds.deinit(a);
    const region = try table.fresh(.region, .general);
    const r = try ts.make(.{ .ref = .{ .region = region, .ty = .bool, .mutability = .not } });
    const s = try ts.make(.{ .ref = .{ .region = .re_static, .ty = .bool, .mutability = .not } });
    try testing.expect(try subtype(&table, s, r, &bounds));
    try testing.expectEqual(region, table.shallow(region));
    try testing.expectEqual(region, ts.get(bounds.items[0]).outlives_region.b);
    const mismatched = try ts.list(&.{ .of(.ty, s), .of(.ty, .bool) });
    const attempted = try ts.list(&.{ .of(.ty, r), .of(.ty, .unit) });
    try testing.expect(!try subtype(&table, mismatched, attempted, &bounds));
    try testing.expectEqual(1, bounds.items.len);
    const fn1 = try ts.make(.{ .fn_ptr = .{ .sig = try ts.make(.{ .sig = .{ .tys = mismatched, .flags = .{}, .abi = .empty } }), .regions = 0 } });
    const params = try ts.list(&.{ .of(.ty, r), .of(.ty, .bool) });
    const fn2 = try ts.make(.{ .fn_ptr = .{ .sig = try ts.make(.{ .sig = .{ .tys = params, .flags = .{}, .abi = .empty } }), .regions = 0 } });
    try testing.expect(try subtype(&table, fn1, fn2, &bounds));
    try testing.expectEqual(region, ts.get(bounds.items[1]).outlives_region.a);
    try testing.expect(try eq(&table, r, s));
    try testing.expectEqual(Term.re_static, table.shallow(region));

    const Def = @import("../ids.zig").Def;
    const Q = struct {
        sig: Term,
        pub fn signature(self: @This(), _: Def) !@import("query.zig").Signature {
            return .{ .sig = self.sig, .regions = 0, .constness = .not, .has_self = false };
        }
    };
    const q = Q{ .sig = try ts.make(.{ .sig = .{ .tys = right, .flags = .{}, .abi = .empty } }) };
    const f = try ts.make(.{ .fn_def = .{ .def = .fromRaw(1), .args = .no_args } });
    const g = try ts.make(.{ .fn_def = .{ .def = .fromRaw(2), .args = .no_args } });
    try testing.expectEqual(f, (try lub(&table, q, .never, f)).?);
    try testing.expectEqual(q.sig, ts.get((try lub(&table, q, f, g)).?).fn_ptr.sig);

    const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 4, .w1 = 0, .w2 = 0, .w3 = 0 } });
    const array = try ts.make(.{ .array = .{ .elem = .i32, .len = len } });
    const slice = try ts.make(.{ .slice = .{ .elem = .i32 } });
    const borrow = try ts.make(.{ .ref = .{ .region = .re_erased, .ty = array, .mutability = .mut } });
    const view = try ts.make(.{ .ref = .{ .region = .re_erased, .ty = slice, .mutability = .not } });
    try testing.expectEqual(view, (try lub(&table, q, view, borrow)).?);

    var pending: std.ArrayList(Deferred) = .empty;
    defer pending.deinit(a);
    const alias = try ts.make(.{ .alias = .{ .kind = .projection, .def = .fromRaw(3), .args = left } });
    const twice = try ts.list(&.{ .of(.ty, alias), .of(.ty, alias) });
    const generalized = try generalize(&table, twice, &pending);
    try testing.expectEqual(1, pending.items.len);
    for (ts.items(generalized)) |arg| try testing.expectEqual(pending.items[0].target, arg.term());
}
