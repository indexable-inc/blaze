//! Equality commits inference only on success. Callers discharge the returned
//! normalization obligations in the surrounding environment.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ty = @import("ty.zig");
const fold = @import("fold.zig");
const infer = @import("infer.zig");
const Table = infer.Table;
const Term = ty.Term;
pub const Error = infer.Error || fold.Error || error{ RelationOverflow, EscapingAliasBinder };

pub fn eq(table: *Table, a: Term, b: Term) Error!bool {
    if (a == b) return true;
    const snap = table.snapshot();
    var success = false;
    defer if (success) table.commit(snap) else table.rollback(snap);
    success = try relate(table, a, b, 0);
    return success;
}

/// Whether a value of one type can be moved to a place of the other in machine code. Types that differ only in how
/// many lifetimes the binder of an fn pointer has are subtypes of each other, but stay two types for `TypeId`.
pub fn interchangeable(ts: ty.Types, a: Term, b: Term) Error!bool {
    if (a == b) return true;
    var table: Table = .codegen(ts.allocator(), ts);
    defer table.deinit();
    return eq(&table, a, b);
}

/// Whether two fn pointers are one type, as reflection sees it: `for<'a> fn(&'a u8, &'a u8)` serves as
/// `for<'a, 'b> fn(&'a u8, &'b u8)` and the other way, but is another type.
pub fn identical(table: *Table, a: ty.Kind, b: ty.Kind) Error!bool {
    var first: Ordered = .{ .ts = table.ts };
    defer first.met.deinit(table.ts.allocator());
    var second: Ordered = .{ .ts = table.ts };
    defer second.met.deinit(table.ts.allocator());
    return eq(table, try first.visit(a.fn_ptr.sig), try second.visit(b.fn_ptr.sig));
}
/// Numbers the lifetimes of one binder by where they first occur in it.
const Ordered = struct {
    ts: ty.Types,
    depth: u32 = 0,
    met: std.ArrayList(u32) = .empty,
    pub fn visit(self: *Ordered, t: Term) Error!Term {
        if (self.ts.flags(t).outer <= self.depth) return t;
        if (self.depth == 128) return error.RelationOverflow;
        const kind = self.ts.tag(t);
        if (kind == .re_bound) {
            const b = self.ts.get(t).re_bound;
            if (b.depth != self.depth) return t;
            const at = std.mem.findScalar(u32, self.met.items, b.index) orelse at: {
                try self.met.append(self.ts.allocator(), b.index);
                break :at self.met.items.len - 1;
            };
            return self.ts.make(.{ .re_bound = .{ .depth = b.depth, .index = @intCast(at) } });
        }
        const enters: u32 = @intFromBool(ty.Types.binds(kind));
        self.depth += enters;
        defer self.depth -= enters;
        return fold.mapChildren(self.ts, t, self);
    }
};

fn variable(tag: ty.Tag) bool {
    return tag == .infer or tag == .ct_infer or tag == .re_infer;
}

fn relate(table: *Table, left: Term, right: Term, depth: u32) Error!bool {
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
    // One pointer type is a subtype of another by its binder. A body leaves that to flow.
    if (tag == .fn_ptr and table.erased and x.fn_ptr.regions != 0 and y.fn_ptr.regions != 0)
        return relate(table, try fold.erase(ts, x.fn_ptr.sig), try fold.erase(ts, y.fn_ptr.sig), depth + 1);
    // Reflection keeps the equality traversal exhaustive when terms gain fields.
    switch (x) {
        .prim => return false,
        .list => |args| {
            if (args.len != y.list.len) return false;
            for (args, y.list) |u, v| {
                if (u.sort != v.sort or !try relate(table, u.term(), v.term(), depth + 1)) return false;
            }
        },
        inline else => |p, k| {
            const q = @field(y, @tagName(k));
            inline for (comptime std.meta.fieldNames(@TypeOf(p))) |name| {
                const u = @field(p, name);
                const v = @field(q, name);
                if (@TypeOf(u) == Term) {
                    if (!try relate(table, u, v, depth + 1)) return false;
                } else if (@TypeOf(u) == ty.Arg) {
                    if (u.sort != v.sort or !try relate(table, u.term(), v.term(), depth + 1)) return false;
                } else if (!std.meta.eql(u, v)) return false;
            }
        },
    }
    return true;
}

pub const Deferred = struct { alias: Term, target: Term };

/// What to do with an alias that names a lifetime of a binder around it. A variable cannot stand for its value,
/// because no variable names a bound lifetime.
pub const Escaping = union(enum) {
    refuse,
    /// Compared as written. Right once `normalize` has left it, or where a difference decides nothing.
    keep,
    /// Its lifetimes become placeholders. The caller releases them when the value is known.
    hold: *fold.Held,
    /// Its lifetimes are erased and a variable stands for its value. Only for the types of a body, which keep no
    /// lifetime: `flow` relates the declared types again.
    erase,
};

/// Break a potential occurs cycle through aliases. The replacement must
/// later equal the normalized alias, even if the variable is already bound.
pub fn generalize(table: *Table, t: Term, obligations: *std.ArrayList(Deferred), escaping: Escaping) Error!Term {
    return replaceAliases(table, t, obligations, escaping, false);
}

/// As `generalize`, but an opaque type stays, since it is no other type: only its arguments change.
pub fn generalizeValues(table: *Table, t: Term, obligations: *std.ArrayList(Deferred), escaping: Escaping) Error!Term {
    return replaceAliases(table, t, obligations, escaping, true);
}

fn replaceAliases(table: *Table, t: Term, obligations: *std.ArrayList(Deferred), escaping: Escaping, keep_opaque: bool) Error!Term {
    const snap = table.snapshot();
    const len = obligations.items.len;
    errdefer {
        table.rollback(snap);
        obligations.shrinkRetainingCapacity(len);
    }
    var ctx: Generalizer = .{ .table = table, .out = obligations, .escaping = escaping, .keep_opaque = keep_opaque };
    defer ctx.seen.deinit(table.a);
    const result = try ctx.visit(try table.resolve(t));
    table.commit(snap);
    return result;
}

const Generalizer = struct {
    /// A term that names an outer binder means something else at another depth.
    const Key = packed struct(u64) { term: Term, binders: u32 };
    table: *Table,
    out: *std.ArrayList(Deferred),
    escaping: Escaping,
    keep_opaque: bool,
    small: [8]struct { Key, Term } = undefined,
    used: usize = 0,
    seen: IdMap(u64, Term) = .empty,
    depth: u32 = 0,
    binders: u32 = 0,

    pub fn visit(self: *Generalizer, t: Term) Error!Term {
        const ts = self.table.ts;
        const flags = ts.flags(t);
        if (!flags.has_alias) return t;
        const key: Key = .{ .term = t, .binders = if (flags.outer != 0) self.binders else 0 };
        for (self.small[0..self.used]) |pair| if (pair[0] == key) return pair[1];
        if (self.seen.get(@bitCast(key))) |v| return v;
        if (self.depth >= 256) return error.RelationOverflow;
        self.depth += 1;
        defer self.depth -= 1;
        const kind = ts.get(t);
        const result = switch (kind) {
            .alias, .ct_unevaluated => blk: {
                if (self.keep_opaque and kind == .alias and kind.alias.kind == .opaque_) break :blk try fold.mapChildren(ts, t, self);
                const alias = if (flags.outer == 0) t else switch (self.escaping) {
                    .refuse => return error.EscapingAliasBinder,
                    .keep => break :blk t,
                    .erase => try fold.erase(ts, t),
                    .hold => |held| opened: {
                        // Before the target: only a variable of this universe or a later one can name them.
                        if (held.levels.items.len == 0) held.universe = try self.table.enter();
                        break :opened try held.hold(ts, t, self.binders);
                    },
                };
                const target = try self.table.fresh(if (kind == .alias) .ty else .const_, .general);
                try self.out.append(self.table.a, .{ .alias = alias, .target = target });
                break :blk target;
            },
            else => blk: {
                const enters: u32 = switch (kind) {
                    .list, .prim => 0,
                    inline else => |payload| @intFromBool(@hasField(@TypeOf(payload), "regions")),
                };
                self.binders += enters;
                defer self.binders -= enters;
                break :blk try fold.mapChildren(ts, t, self);
            },
        };
        if (self.used < self.small.len) {
            self.small[self.used] = .{ key, result };
            self.used += 1;
        } else try self.seen.put(self.table.a, @bitCast(key), result);
        return result;
    }
};

test "rust.types relations rollback, regions and alias obligations" {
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

    const region = try table.fresh(.region, .general);
    const r = try ts.make(.{ .ref = .{ .region = region, .ty = .bool, .mutability = .not } });
    const s = try ts.make(.{ .ref = .{ .region = .re_static, .ty = .bool, .mutability = .not } });
    try testing.expect(try eq(&table, r, s));
    try testing.expectEqual(Term.re_static, table.shallow(region));

    var pending: std.ArrayList(Deferred) = .empty;
    defer pending.deinit(a);
    const alias = try ts.make(.{ .alias = .{ .kind = .projection, .def = .fromRaw(3), .args = left } });
    const twice = try ts.list(&.{ .of(.ty, alias), .of(.ty, alias) });
    const generalized = try generalize(&table, twice, &pending, .refuse);
    try testing.expectEqual(1, pending.items.len);
    for (ts.items(generalized)) |arg| try testing.expectEqual(pending.items[0].target, arg.term());

    // `for<'a> fn(&'a bool) -> <.. 'a, 'outer ..>` under one more binder.
    const near = try ts.make(.{ .re_bound = .{ .depth = 0, .index = 0 } });
    const outer = try ts.make(.{ .re_bound = .{ .depth = 1, .index = 0 } });
    const lent = try ts.make(.{ .ref = .{ .region = near, .ty = .bool, .mutability = .not } });
    const passed = try ts.make(.{ .ref = .{ .region = outer, .ty = .bool, .mutability = .not } });
    const escaping = try ts.make(.{ .alias = .{ .kind = .projection, .def = .fromRaw(3), .args = try ts.list(&.{ .of(.region, near), .of(.region, outer) }) } });
    const pointer = struct {
        fn of(types: ty.Types, x: Term, y: Term) !Term {
            const tys = try types.list(&.{ .of(.ty, x), .of(.ty, y) });
            return types.make(.{ .fn_ptr = .{ .sig = try types.make(.{ .sig = .{ .tys = tys, .flags = .{}, .abi = .empty } }), .regions = 1 } });
        }
    }.of;
    const whole = try pointer(ts, lent, escaping);
    try testing.expectError(error.EscapingAliasBinder, generalize(&table, whole, &pending, .refuse));
    try testing.expectEqual(whole, try generalize(&table, whole, &pending, .keep));
    try testing.expectEqual(1, pending.items.len);
    const early = try table.fresh(.ty, .general);
    var held: fold.Held = .{};
    defer held.levels.deinit(ts.allocator());
    const open = try generalize(&table, whole, &pending, .{ .hold = &held });
    try testing.expectEqual(0, ts.flags(pending.items[1].alias).outer);
    for ([_]Term{ lent, passed }) |value| {
        const snap = table.snapshot();
        defer table.rollback(snap);
        const opened = try held.hold(ts, value, 1);
        try testing.expectError(error.UniverseLeak, table.bind(early, opened));
        try table.bind(pending.items[1].target, opened);
        try testing.expectEqual(try pointer(ts, lent, value), try held.release(ts, try table.resolve(open)));
    }
}
