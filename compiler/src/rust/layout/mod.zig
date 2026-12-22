//! 64-bit targets. Offsets are indexed by declaration order.
const std = @import("std");
const ty = @import("../types/ty.zig");
const Repr = @import("../items/query.zig").Adt.Repr;
const A = std.mem.Allocator;
pub const Cache = @import("query.zig").Cache;
pub const Metadata = enum { none, length, vtable, foreign };
pub const Class = enum { scalar, pair, aggregate, vector };
pub const Niche = struct { offset: u64 = 0, width: u8 = 0, first: u64 = 0, count: u64 = 0 };
pub const Tag = union(enum) { none, direct: u8, niche: struct { payload: usize, encoding: Niche } };
pub const Layout = struct {
    size: u64 = 0,
    alignment: u32 = 1,
    class: Class = .aggregate,
    metadata: Metadata = .none,
    niche: Niche = .{},
    tag: Tag = .none,
    offsets: []const u64 = &.{},
    variants: []const Layout = &.{},
    uninhabited: bool = false,
};
fn scalar(width: u8) Layout {
    return .{ .size = width, .alignment = width, .class = .scalar };
}
pub fn primitive(p: ty.Prim) Layout {
    return switch (p) {
        .never => .{ .uninhabited = true },
        .str => .{ .metadata = .length },
        .bool => .{ .size = 1, .class = .scalar, .niche = .{ .width = 1, .first = 2, .count = 254 } },
        .char => .{ .size = 4, .alignment = 4, .class = .scalar, .niche = .{ .width = 4, .first = 0x110000, .count = 0xffef0000 } },
        .u8, .i8 => scalar(1),
        .u16, .i16, .f16 => scalar(2),
        .u32, .i32, .f32 => scalar(4),
        .u64, .i64, .f64, .usize, .isize => scalar(8),
        .u128, .i128, .f128 => scalar(16),
    };
}
pub fn pointer(nonnull: bool, metadata: Metadata) Layout {
    const wide = metadata == .length or metadata == .vtable;
    var out: Layout = if (wide) .{ .size = 16, .alignment = 8, .class = .pair, .offsets = &.{ 0, 8 } } else scalar(8);
    if (nonnull or metadata == .vtable) out.niche = .{ .offset = if (nonnull) 0 else 8, .width = 8, .count = 1 };
    return out;
}
fn bounded(n: u128) !u64 {
    if (n > std.math.maxInt(i64)) return error.LayoutTooLarge;
    return @intCast(n);
}
fn round(n: u64, alignment: u32) !u64 {
    return bounded(std.mem.alignForward(u64, n, alignment));
}
pub fn array(elem: Layout, len: u64) !Layout {
    if (elem.metadata != .none) return error.UnsizedElement;
    return .{ .size = try bounded(@as(u128, elem.size) * len), .alignment = elem.alignment, .niche = if (len == 0) .{} else elem.niche, .uninhabited = len != 0 and elem.uninhabited };
}
pub fn vector(elem: Layout, len: u64) !Layout {
    const size = (try array(elem, len)).size;
    if (elem.class != .scalar or (size != 8 and size != 16)) return error.UnsupportedVector;
    return .{ .size = size, .alignment = @intCast(size), .class = .vector };
}
fn validate(r: Repr) !void {
    if (r.scalable or r.simd) return error.UnsupportedVector;
    for ([_]u32{ r.pack orelse 1, r.alignment orelse 1 }) |v| if (!std.math.isPowerOfTwo(v) or v > 1 << 29) return error.InvalidAlignment;
}
const Order = struct {
    fields: []const Layout,
    pack: ?u32,
    largest: u64 = 0,
    strongest: u32 = 1,
    end: bool = false,

    fn rank(o: Order, f: Layout) u64 {
        if (o.pack) |p| return @min(p, f.alignment);
        const effective = @ctz(@max(f.size, @as(u64, f.alignment)));
        if (o.largest == 0) return effective;
        if (!o.end) return @min(effective, @ctz(o.strongest));
        return if (f.niche.count == o.largest) @ctz(f.alignment) else effective;
    }
    fn before(o: Order, i: usize, j: usize) bool {
        const x = o.fields[i];
        const y = o.fields[j];
        if (o.rank(x) != o.rank(y)) return o.rank(x) > o.rank(y);
        const a = x.niche;
        const b = y.niche;
        if (a.count != b.count) return if (o.end) a.count < b.count else a.count > b.count;
        if (a.count != 0) {
            if (!o.end) return a.offset < b.offset;
            return x.size - a.offset - a.width > y.size - b.offset - b.width;
        }
        return false;
    }
};

pub fn record(a: A, fields: []const Layout, r: Repr) !Layout {
    try validate(r);
    var by = Order{ .fields = fields, .pack = r.pack };
    for (fields) |f| {
        by.strongest = @max(by.strongest, f.alignment);
        by.largest = @max(by.largest, f.niche.count);
    }
    const order = try a.alloc(usize, fields.len);
    defer a.free(order);
    const front = try place(a, order, by, r);
    if (r.c or front.metadata != .none or front.niche.offset == 0) return front;
    const space = front.size - front.niche.offset - front.niche.width;
    if (space == 0) return front;
    // Prefer the end only when it leaves a larger contiguous area for
    // another variant. Ties keep the niche near the start.
    by.end = true;
    const back = try place(a, order, by, r);
    if (back.niche.offset > @max(space, front.niche.offset)) {
        a.free(front.offsets);
        return back;
    }
    a.free(back.offsets);
    return front;
}

fn place(a: A, order: []usize, by: Order, r: Repr) !Layout {
    const fields = by.fields;
    var out: Layout = .{ .alignment = r.alignment orelse 1 };
    const offsets = try a.alloc(u64, fields.len);
    errdefer a.free(offsets);
    out.offsets = offsets;
    for (order, 0..) |*i, k| i.* = k;
    const tail = fields.len > 0 and fields[fields.len - 1].metadata != .none;
    if (!r.c) std.mem.sort(usize, order[0 .. order.len - @as(usize, @intFromBool(tail))], by, Order.before);
    var live: usize = 0;
    var first: Layout = .{};
    var second: Layout = .{};
    for (order) |i| {
        const f = fields[i];
        if (f.metadata != .none and i + 1 != fields.len) return error.UnsizedNonTail;
        const alignment = @min(f.alignment, r.pack orelse f.alignment);
        out.alignment = @max(out.alignment, alignment);
        const at = try round(out.size, alignment);
        offsets[i] = at;
        out.size = try bounded(at + f.size);
        out.metadata = f.metadata;
        out.uninhabited = out.uninhabited or f.uninhabited;
        if (f.niche.count > out.niche.count or (by.end and f.niche.count == by.largest)) {
            out.niche = f.niche;
            out.niche.offset += at;
        }
        if (f.size != 0) {
            if (live == 0) first = f;
            if (live == 1) second = f;
            live += 1;
        }
    }
    out.size = try round(out.size, out.alignment);
    if (tail) return out;
    if (live == 1 and out.size == first.size and out.alignment == first.alignment and (!r.c or r.transparent or first.class == .pair)) out.class = first.class;
    if (live == 2 and first.class == .scalar and second.class == .scalar and out.alignment == @max(first.alignment, second.alignment) and (r.pack orelse out.alignment) >= out.alignment) out.class = .pair;
    return out;
}
pub fn unionLayout(fields: []const Layout, r: Repr) !Layout {
    try validate(r);
    var out: Layout = .{ .alignment = r.alignment orelse 1 };
    for (fields) |f| {
        if (f.metadata != .none) return error.UnsizedUnion;
        out.size = @max(out.size, f.size);
        out.alignment = @max(out.alignment, @min(f.alignment, r.pack orelse f.alignment));
    }
    out.size = try round(out.size, out.alignment);
    return out;
}
/// Implicit consecutive discriminants. Larger variants need placement relative to a tag prefix.
pub fn enumeration(a: A, variants: []const Layout, r: Repr) !Layout {
    try validate(r);
    if (variants.len == 0) return primitive(.never);
    if (variants.len == 1 and !r.c and r.int == null) {
        var out = variants[0];
        out.variants = variants;
        return out;
    }
    var payload: ?usize = null;
    var alignment: u32 = 1;
    for (variants, 0..) |v, i| {
        if (v.metadata != .none) return error.UnsizedVariant;
        alignment = @max(alignment, v.alignment);
        if (v.size != 0) {
            if (payload != null) return error.MultiplePayloadLayouts;
            payload = i;
        } else if (v.alignment != 1) return error.AlignedEmptyVariant;
    }
    const count = variants.len - 1;
    if (payload) |i| {
        var out = variants[i];
        if (!r.c and r.int == null and out.niche.count >= count) {
            out.tag = .{ .niche = .{ .payload = i, .encoding = out.niche } };
            out.variants = variants;
            out.niche.first += count;
            out.niche.count -= count;
            out.alignment = @max(out.alignment, r.alignment orelse 1);
            out.size = try round(out.size, out.alignment);
            if (out.alignment != alignment) out.class = .aggregate;
            return out;
        }
    }
    const min: u32 = if (count <= 255) 1 else if (count <= 65535) 2 else 4;
    const width: u32 = if (r.int) |p| @intCast(primitive(p).size) else if (r.c) 4 else @max(min, @min(8, alignment));
    if (width < min) return error.DiscriminantOverflow;
    var out = try unionLayout(variants, r);
    out.alignment = @max(width, out.alignment);
    const start = try round(width, alignment);
    out.size = try round(try bounded(start + out.size), out.alignment);
    out.tag = .{ .direct = @intCast(width) };
    const placed = try a.dupe(Layout, variants);
    out.variants = placed;
    if (payload) |i| {
        const v = &placed[i];
        if (v.offsets.len > 1 and !r.c) return error.VariantFieldPlacement;
        const offsets = try a.dupe(u64, v.offsets);
        for (offsets) |*offset| offset.* += start;
        v.offsets = offsets;
        v.size = out.size;
        v.alignment = out.alignment;
        if (v.class == .scalar and out.alignment == @max(width, alignment)) out.class = .pair;
    } else if (out.size == width) out.class = .scalar;
    if (width <= 4) out.niche = .{ .width = @intCast(width), .first = variants.len, .count = (@as(u64, 1) << @intCast(width * 8)) - variants.len };
    return out;
}
test "rust.layout oracle A through S and overflow" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const byte = primitive(.u8);
    const word = primitive(.u32);
    const wide = primitive(.u64);
    const fields = &[_]Layout{ byte, wide, primitive(.u16) };
    const Case = struct { repr: Repr, size: u64, alignment: u32, offsets: [3]u64 };
    for ([_]Case{
        .{ .repr = .{}, .size = 16, .alignment = 8, .offsets = .{ 10, 0, 8 } },
        .{ .repr = .{ .c = true }, .size = 24, .alignment = 8, .offsets = .{ 0, 8, 16 } },
        .{ .repr = .{ .pack = 2 }, .size = 12, .alignment = 2, .offsets = .{ 10, 0, 8 } },
        .{ .repr = .{ .alignment = 32 }, .size = 32, .alignment = 32, .offsets = .{ 10, 0, 8 } },
    }) |c| {
        const l = try record(a, fields, c.repr);
        try t.expectEqual(c.size, l.size);
        try t.expectEqual(c.alignment, l.alignment);
        try t.expectEqualSlices(u64, &c.offsets, l.offsets);
    }
    const e = try record(a, &.{ .{}, wide }, .{ .transparent = true });
    try t.expectEqual(Class.scalar, e.class);
    try t.expectEqual(8, e.size);
    const f = try vector(word, 4);
    try t.expectEqual(16, f.size);
    try t.expectEqual(16, f.alignment);
    const g = try enumeration(a, &.{ .{}, primitive(.bool) }, .{});
    try t.expectEqual(1, g.size);
    try t.expectEqual(2, g.tag.niche.encoding.first);
    for ([_]Repr{ .{}, .{ .c = true }, .{ .int = .u8 } }, [_]u8{ 4, 4, 1 }) |r, width| {
        const l = try enumeration(a, &.{ .{}, try record(a, &.{word}, .{}) }, r);
        try t.expectEqual(8, l.size);
        try t.expectEqual(width, l.tag.direct);
        try t.expectEqual(4, l.variants[1].offsets[0]);
    }
    const k = try record(a, &.{ byte, try array(byte, 8), word }, .{});
    try t.expectEqualSlices(u64, &.{ 12, 0, 8 }, k.offsets);
    const l = try record(a, &.{ byte, primitive(.bool), primitive(.u16) }, .{});
    try t.expectEqualSlices(u64, &.{ 2, 3, 0 }, l.offsets);
    const m = try enumeration(a, &.{ .{}, pointer(true, .length) }, .{});
    try t.expectEqual(16, m.size);
    try t.expectEqual(Class.pair, m.class);
    const flag = primitive(.bool);
    const half = primitive(.u16);
    const Example = struct { fields: []const Layout, offsets: []const u64, size: u64, alignment: u32 };
    for ([_]Example{
        .{ .fields = &.{ byte, flag }, .offsets = &.{ 1, 0 }, .size = 2, .alignment = 1 },
        .{ .fields = &.{ try array(byte, 4), word, byte }, .offsets = &.{ 0, 4, 8 }, .size = 12, .alignment = 4 },
        .{ .fields = &.{ flag, byte, half }, .offsets = &.{ 3, 2, 0 }, .size = 4, .alignment = 2 },
        .{ .fields = &.{ byte, half, flag, byte }, .offsets = &.{ 2, 0, 4, 3 }, .size = 6, .alignment = 2 },
        .{ .fields = &.{ byte, byte, flag, byte }, .offsets = &.{ 1, 2, 0, 3 }, .size = 4, .alignment = 1 },
        .{ .fields = &.{ byte, byte, flag, word }, .offsets = &.{ 4, 5, 6, 0 }, .size = 8, .alignment = 4 },
    }) |example| {
        const result = try record(a, example.fields, .{});
        try t.expectEqualSlices(u64, example.offsets, result.offsets);
        try t.expectEqual(example.size, result.size);
        try t.expectEqual(example.alignment, result.alignment);
    }
    try t.expectError(error.LayoutTooLarge, array(wide, 1 << 60));
}
test {
    _ = @import("query.zig");
}
