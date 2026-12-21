//! Concrete LP64 layouts. Keep one table per target and query session.
const std = @import("std");
const ty = @import("ty.zig");
const fold = @import("fold.zig");
const query = @import("../items/query.zig");
const Def = @import("../ids.zig").Def;
const Term = ty.Term;
const Adt = query.Adt;

pub const Target = enum { aarch64, x86_64 };
pub const Gap = error{
    LayoutOverflow,
    LayoutRecursion,
    LayoutUnsized,
    LayoutUnknownMetadata,
    LayoutNonConcrete,
    LayoutArrayLength,
    LayoutSimd,
    LayoutEnumPayload,
    LayoutDiscriminant,
    LayoutRepresentation,
    LayoutGenericTail,
};

pub const Error = Gap || fold.Error || query.Error;

pub const Niche = struct {
    offset: u64 = 0,
    bytes: u8 = 0,
    first: u128 = 0,
    count: u128 = 0,
};

pub const Layout = struct {
    size: u64 = 0,
    alignment: u32 = 1,
    niche: Niche = .{},
    start: usize = 0,
    count: usize = 0,
};

const Field = struct {
    index: usize,
    value: Layout,
};

const Order = struct {
    pack: ?u32,
    largest: u128 = 0,
    strongest: u32 = 1,
    end: bool = false,

    fn group(o: Order, v: Layout) u64 {
        if (o.pack) |p| return @min(v.alignment, p);
        const effective = @ctz(@max(v.size, @as(u64, v.alignment)));
        if (o.largest == 0) return effective;
        if (!o.end) return @min(effective, @ctz(o.strongest));
        if (v.niche.count == o.largest) return @ctz(v.alignment);
        return effective;
    }

    fn less(o: Order, x: Field, y: Field) bool {
        const a = x.value;
        const b = y.value;
        if (o.group(a) != o.group(b)) return o.group(a) > o.group(b);
        if (a.niche.count != b.niche.count) return if (o.end) a.niche.count < b.niche.count else a.niche.count > b.niche.count;
        if (a.niche.count != 0) {
            if (o.end) {
                const d1 = a.size - a.niche.offset - a.niche.bytes;
                const d2 = b.size - b.niche.offset - b.niche.bytes;
                if (d1 != d2) return d1 > d2;
            } else if (a.niche.offset != b.niche.offset) return a.niche.offset < b.niche.offset;
        }
        return x.index < y.index;
    }
};

fn alignTo(n: u64, alignment: u32) Gap!u64 {
    if (!std.math.isPowerOfTwo(alignment) or alignment > 1 << 29) return error.LayoutRepresentation;
    const mask: u64 = alignment - 1;
    if (n > std.math.maxInt(i64) - mask) return error.LayoutOverflow;
    return (n + mask) & ~mask;
}

fn primitive(p: ty.Prim) Gap!Layout {
    const size: u8 = switch (p) {
        .never => return .{},
        .str => return error.LayoutUnsized,
        .bool, .i8, .u8 => 1,
        .i16, .u16, .f16 => 2,
        .i32, .u32, .char, .f32 => 4,
        .i64, .u64, .isize, .usize, .f64 => 8,
        .i128, .u128, .f128 => 16,
    };
    var result: Layout = .{ .size = size, .alignment = size };
    if (p == .bool) result.niche = .{ .bytes = 1, .first = 2, .count = 254 };
    if (p == .char) result.niche = .{ .bytes = 4, .first = 0x110000, .count = 0xffef0000 };
    return result;
}

fn place(fields: []Field, offsets: []u64, repr: Adt.Repr, is_union: bool, order: Order) Gap!Layout {
    if (!repr.c and !is_union) std.mem.sortUnstable(Field, fields, order, Order.less);
    var out: Layout = .{ .alignment = repr.alignment orelse 1, .count = fields.len };
    for (fields) |f| {
        const v = f.value;
        const alignment = @min(repr.pack orelse v.alignment, v.alignment);
        const at = try alignTo(if (is_union) 0 else out.size, alignment);
        offsets[f.index] = at;
        out.alignment = @max(out.alignment, alignment);
        out.size = @max(out.size, at + v.size);
        if (!is_union and (v.niche.count > out.niche.count or (order.end and v.niche.count == out.niche.count and v.niche.count != 0))) {
            out.niche = v.niche;
            out.niche.offset += at;
        }
    }
    out.size = try alignTo(out.size, out.alignment);
    return out;
}

pub const Table = struct {
    a: std.mem.Allocator,
    ts: ty.Types,
    target: Target,
    cache: std.AutoHashMapUnmanaged(Term, Layout) = .empty,
    offsets: std.ArrayList(u64) = .empty,
    stack: std.ArrayList(Field) = .empty,
    alt: std.ArrayList(u64) = .empty,

    pub fn deinit(self: *Table) void {
        self.cache.deinit(self.a);
        self.offsets.deinit(self.a);
        self.stack.deinit(self.a);
        self.alt.deinit(self.a);
    }

    /// Declaration order, valid until the next layout query.
    pub fn fieldOffsets(self: *const Table, l: Layout) []const u64 {
        return self.offsets.items[l.start..][0..l.count];
    }

    pub fn of(self: *Table, q: anytype, t: Term) Error!Layout {
        return self.compute(q, t, 0);
    }

    fn compute(self: *Table, q: anytype, t: Term, depth: u32) Error!Layout {
        if (depth >= 128) return error.LayoutRecursion;
        if (self.cache.get(t)) |l| return l;
        if (t.isLocal()) return error.LayoutNonConcrete;
        const result: Layout = switch (self.ts.get(t)) {
            .prim => |p| try primitive(p),
            .fn_def => .{},
            .fn_ptr => .{ .size = 8, .alignment = 8, .niche = .{ .bytes = 8, .count = 1 } },
            inline .ref, .ptr => |p, k| try self.pointer(q, p.ty, k == .ref, depth + 1),
            .slice, .dynamic, .foreign => return error.LayoutUnsized,
            .tuple => |v| try self.record(q, self.ts.items(v.elems), .no_args, .{}, false, depth + 1),
            .array => |v| blk: {
                const elem = try self.compute(q, v.elem, depth + 1);
                const len = switch (self.ts.get(v.len)) {
                    .ct_int => |c| if (c.w2 | c.w3 == 0) @as(u64, c.w0) | (@as(u64, c.w1) << 32) else return error.LayoutArrayLength,
                    else => return error.LayoutArrayLength,
                };
                const bytes = std.math.mul(u64, len, elem.size) catch return error.LayoutOverflow;
                if (bytes > std.math.maxInt(i64)) return error.LayoutOverflow;
                break :blk .{ .size = bytes, .alignment = elem.alignment, .niche = if (len != 0) elem.niche else .{} };
            },
            .adt => |v| blk: {
                const d = try q.adt(v.def);
                if (d.repr.simd or d.repr.scalable) return error.LayoutSimd;
                if (d.kind == .enum_) break :blk try self.enumeration(q, d, v.args, depth + 1);
                if (d.variants.len != 1) return error.LayoutRepresentation;
                var l = try self.record(q, d.variants[0].fields, v.args, d.repr, d.kind == .union_, depth + 1);
                if (d.flags.unsafe_cell) l.niche = .{};
                break :blk l;
            },
            else => return error.LayoutNonConcrete,
        };
        try self.cache.put(self.a, t, result);
        return result;
    }

    fn pointer(self: *Table, q: anytype, t: Term, reference: bool, depth: u32) Error!Layout {
        if (depth >= 128) return error.LayoutRecursion;
        var l: Layout = .{ .size = 8, .alignment = 8 };
        if (reference) l.niche = .{ .bytes = 8, .count = 1 };
        switch (self.ts.get(t)) {
            .slice => l.size = 16,
            .prim => |p| if (p == .str) {
                l.size = 16;
            },
            .dynamic => {
                l.size = 16;
                if (!reference) l.niche = .{ .offset = 8, .bytes = 8, .count = 1 };
            },
            .adt => |v| {
                const d = try q.adt(v.def);
                if (d.kind == .struct_ and d.variants.len == 1) {
                    const fields = d.variants[0].fields;
                    if (fields.len != 0) return self.pointer(q, try fold.subst(self.ts, try q.typeOf(fields[fields.len - 1]), v.args), reference, depth + 1);
                }
            },
            .tuple => |v| {
                const fields = self.ts.items(v.elems);
                if (fields.len != 0) return self.pointer(q, fields[fields.len - 1].term(), reference, depth + 1);
            },
            .ptr, .ref, .array, .fn_ptr, .fn_def, .closure, .coroutine, .coroutine_closure, .foreign => {},
            else => return error.LayoutUnknownMetadata,
        }
        return l;
    }

    fn record(self: *Table, q: anytype, items: anytype, args: Term, repr: Adt.Repr, is_union: bool, depth: u32) Error!Layout {
        const base = self.stack.items.len;
        defer self.stack.shrinkRetainingCapacity(base);
        var order: Order = .{ .pack = repr.pack };
        for (items, 0..) |item, i| {
            const t = if (@TypeOf(item) == Def) blk: {
                const raw = try q.typeOf(item);
                if (!repr.c and !is_union and i + 1 == items.len and self.ts.tag(raw) == .param and items.len > 1) return error.LayoutGenericTail;
                break :blk try fold.subst(self.ts, raw, args);
            } else item.term();
            const l = try self.compute(q, t, depth);
            order.largest = @max(order.largest, l.niche.count);
            order.strongest = @max(order.strongest, l.alignment);
            try self.stack.append(self.a, .{ .index = i, .value = l });
        }
        const fields = self.stack.items[base..];
        const start = self.offsets.items.len;
        const offsets = try self.offsets.addManyAsSlice(self.a, items.len);
        errdefer self.offsets.shrinkRetainingCapacity(start);
        var l = try place(fields, offsets, repr, is_union, order);
        if (!repr.c and l.niche.offset != 0 and fields.len > 1) {
            const tail = l.size - l.niche.offset - l.niche.bytes;
            if (tail > 0) {
                order.end = true;
                try self.alt.resize(self.a, items.len);
                const alt = try place(fields, self.alt.items, repr, is_union, order);
                if (alt.niche.offset > @max(l.niche.offset, tail)) {
                    @memcpy(offsets, self.alt.items);
                    l = alt;
                }
            }
        }
        l.start = start;
        return l;
    }

    fn enumeration(self: *Table, q: anytype, d: *const Adt, args: Term, depth: u32) Error!Layout {
        const n = d.variants.len;
        const r = d.repr;
        if (n == 0) return .{};
        if (r.alignment != null or r.pack != null) return error.LayoutRepresentation;
        var payload: ?[]const Def = null;
        for (d.variants) |v| {
            if (v.discriminant != .previous_plus_one) return error.LayoutDiscriminant;
            if (v.fields.len == 0) continue;
            if (payload != null) return error.LayoutEnumPayload;
            payload = v.fields;
        }
        if (payload) |items| {
            if (r.c or r.int != null) return error.LayoutEnumPayload;
            var l = try self.record(q, items, args, r, false, depth);
            if (n == 1) return l;
            if (items.len != 1 or l.niche.count < n - 1) return error.LayoutEnumPayload;
            l.niche.count -= n - 1;
            l.niche.first += n - 1;
            if (l.niche.count == 0) l.niche = .{};
            return l;
        }
        if (n == 1 and r.int == null and !r.c) return .{};
        const tag = r.int orelse if (r.c or n > 65536) ty.Prim.u32 else if (n > 256) ty.Prim.u16 else ty.Prim.u8;
        var l = try primitive(tag);
        switch (tag) {
            .i8, .i16, .i32, .i64, .isize, .u8, .u16, .u32, .u64, .usize => {},
            else => return error.LayoutDiscriminant,
        }
        const total = @as(u128, 1) << @intCast(l.size * 8);
        if (n > total) return error.LayoutDiscriminant;
        if (n != total) l.niche = .{ .bytes = @intCast(l.size), .first = n, .count = total - n };
        return l;
    }
};

test "rust.types LP64 field offsets, niches and object size bound" {
    const testing = std.testing;
    const global = try testing.allocator.create(ty.Global);
    defer testing.allocator.destroy(global);
    try global.init(testing.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const Q = struct {
        data: Adt,
        pub fn adt(q: *const @This(), _: Def) query.Error!*const Adt {
            return &q.data;
        }
        pub fn typeOf(_: *const @This(), f: Def) query.Error!Term {
            const fields = [_]ty.Prim{ .u8, .u64, .bool, .u16 };
            return .prim(fields[f.index]);
        }
    };
    const v: Adt.Variant = .{ .def = .none, .constructor = null, .shape = .tuple, .fields = &.{ .fromRaw(0), .fromRaw(1), .fromRaw(2), .fromRaw(3) }, .discriminant = .previous_plus_one };
    const cases = [_]struct { repr: Adt.Repr, size: u64, alignment: u32, offsets: [4]u64 }{
        .{ .repr = .{}, .size = 16, .alignment = 8, .offsets = .{ 10, 0, 11, 8 } },
        .{ .repr = .{ .c = true }, .size = 24, .alignment = 8, .offsets = .{ 0, 8, 16, 18 } },
        .{ .repr = .{ .c = true, .pack = 2 }, .size = 14, .alignment = 2, .offsets = .{ 0, 2, 10, 12 } },
    };
    for ([_]Target{ .aarch64, .x86_64 }) |target| {
        var table: Table = .{ .a = testing.allocator, .ts = ts, .target = target };
        defer table.deinit();
        var q: Q = .{ .data = .{ .kind = .struct_, .variants = &.{v}, .repr = .{} } };
        for (cases, 0..) |c, i| {
            q.data.repr = c.repr;
            const l = try table.of(&q, try ts.make(.{ .adt = .{ .def = .fromRaw(@intCast(i)), .args = .no_args } }));
            try testing.expectEqual(c.size, l.size);
            try testing.expectEqual(c.alignment, l.alignment);
            try testing.expectEqualSlices(u64, &c.offsets, table.fieldOffsets(l));
            try testing.expectEqual(c.offsets[2], l.niche.offset);
        }
        var unit = v;
        unit.fields = &.{};
        var payload = v;
        payload.fields = &.{.fromRaw(2)};
        q.data = .{ .kind = .enum_, .variants = &.{ unit, payload }, .repr = .{} };
        const n = try table.of(&q, try ts.make(.{ .adt = .{ .def = .fromRaw(3), .args = .no_args } }));
        try testing.expectEqual(1, n.size);
        try testing.expectEqual(253, n.niche.count);
        q.data.variants = &.{ unit, unit, unit };
        const e = try table.of(&q, try ts.make(.{ .adt = .{ .def = .fromRaw(4), .args = .no_args } }));
        try testing.expectEqual(1, e.size);
        try testing.expectEqual(253, e.niche.count);
        const slice = try ts.make(.{ .slice = .{ .elem = .i32 } });
        const wide = try table.of(&q, try ts.make(.{ .ref = .{ .region = .re_erased, .ty = slice, .mutability = .not } }));
        try testing.expectEqual(16, wide.size);
        try testing.expectEqual(1, wide.niche.count);
        try testing.expectError(error.LayoutUnsized, table.of(&q, slice));
        const pair = try table.of(&q, try ts.make(.{ .tuple = .{ .elems = try ts.list(&.{ .of(.ty, .prim(.u8)), .of(.ty, .prim(.u64)) }) } }));
        try testing.expectEqualSlices(u64, &.{ 8, 0 }, table.fieldOffsets(pair));
        const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 0, .w1 = 1 << 30, .w2 = 0, .w3 = 0 } });
        try testing.expectError(error.LayoutOverflow, table.of(&q, try ts.make(.{ .array = .{ .elem = .i32, .len = len } })));
    }
}
