//! 64-bit targets. Offsets are indexed by declaration order.
const std = @import("std");
const ty = @import("../types/ty.zig");
const Repr = @import("../types/query.zig").Adt.Repr;
const A = std.mem.Allocator;
pub const Cache = @import("query.zig").Cache;
pub const Frame = @import("query.zig").Frame;
const math = std.math;
const mem = std.mem;
pub const Metadata = enum { none, length, vtable, foreign };
pub const Class = enum { scalar, pair, aggregate, vector };

pub fn mask(width: u8) u128 {
    return @as(u128, math.maxInt(u128)) >> @intCast(128 - @as(u32, width) * 8);
}

/// A scalar inside the value and its valid range, which may wrap. The values
/// outside it are free. Width zero means there is no such scalar.
pub const Niche = struct {
    offset: u64 = 0,
    width: u8 = 0,
    start: u128 = 0,
    end: u128 = 0,

    pub fn count(n: Niche) u128 {
        return if (n.width == 0) 0 else (n.start -% n.end -% 1) & mask(n.width);
    }

    /// Takes values next to the valid range, on rustc's choice of side.
    pub fn reserve(n: Niche, want: u128) ?struct { value: u128, rest: Niche } {
        if (want > n.count()) return null;
        const max = mask(n.width);
        const after = (n.end +% want) & max;
        const down = if (want == 1 and (n.start != 0 or n.end != 1))
            n.distance(n.start -% 1) <= n.distance(n.end +% 1)
        else if (n.start > n.end)
            false
        else if (n.start <= max - n.end)
            want <= n.start
        else
            after >= 1 and after <= n.end;
        var rest = n;
        if (down) rest.start = (n.start -% want) & max else rest.end = after;
        return .{ .value = if (down) rest.start else (n.end +% 1) & max, .rest = rest };
    }

    /// How far a value is from zero, read as a signed number.
    fn distance(n: Niche, value: u128) u128 {
        const v = value & mask(n.width);
        return @min(v, (0 -% v) & mask(n.width));
    }
};
pub const Tag = union(enum) {
    none,
    /// The only variant that can hold a value, so nothing is stored.
    single: usize,
    direct: u8,
    /// Variants `first..=last` count up from `value`. Every other value of the scalar is the payload's.
    niche: struct { payload: usize, first: usize, last: usize, offset: u64, width: u8, value: u128 },
};
pub const variants_api = @import("variants.zig");
pub const widths = @import("widths.zig");
pub const shapes = @import("shapes.zig");
pub const enumeration = variants_api.enumeration;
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

    pub fn extent(l: *const Layout) Extent {
        return .{ .size = l.size, .alignment = l.alignment, .class = l.class, .metadata = l.metadata };
    }
};
/// What code asks of a value that it only moves or measures.
pub const Extent = struct {
    size: u64 = 0,
    alignment: u32 = 1,
    class: Class = .aggregate,
    metadata: Metadata = .none,

    pub fn times(elem: Extent, len: u64) !Extent {
        if (elem.metadata != .none) return error.UnsizedElement;
        return .{ .size = try bounded(@as(u128, elem.size) * len), .alignment = elem.alignment };
    }
};

/// For records that a test writes itself, which no cache holds.
pub fn held(a: A, l: Layout) !*const Layout {
    const own = try a.create(Layout);
    own.* = l;
    return own;
}

/// Primitives have no entry in a cache, but a layout that others can point at. `word` is `Types.word`.
pub fn known(p: ty.Prim, word: u8) *const Layout {
    const all = comptime blk: {
        const prims = std.enums.values(ty.Prim);
        var out: [prims.len]Layout = undefined;
        for (prims) |x| out[@backingInt(x)] = primitive(x, 8);
        break :blk out;
    };
    return &all[@backingInt(p.fixed(word))];
}

fn scalar(width: u8) Layout {
    return .{ .size = width, .alignment = width, .class = .scalar };
}

pub fn primitive(p: ty.Prim, word: u8) Layout {
    return switch (p) {
        .never => .{ .uninhabited = true },
        .str => .{ .metadata = .length },
        .bool => .{ .size = 1, .class = .scalar, .niche = .{ .width = 1, .start = 0, .end = 1 } },
        .char => .{
            .size = 4,
            .alignment = 4,
            .class = .scalar,
            .niche = .{ .width = 4, .start = 0, .end = 0x10ffff },
        },
        .u8, .i8 => scalar(1),
        .u16, .i16, .f16 => scalar(2),
        .u32, .i32, .f32 => scalar(4),
        .u64, .i64, .f64 => scalar(8),
        .usize, .isize => scalar(word),
        .u128, .i128, .f128 => scalar(16),
    };
}

pub fn pointer(nonnull: bool, metadata: Metadata, word: u8) Layout {
    std.debug.assert(word == 4 or word == 8);
    const wide = metadata == .length or metadata == .vtable;
    var out: Layout = if (wide)
        .{ .size = 2 * word, .alignment = word, .class = .pair, .offsets = if (word == 8) &.{ 0, 8 } else &.{ 0, 4 } }
    else
        scalar(word);
    if (nonnull or metadata == .vtable) {
        out.niche = .{ .offset = if (nonnull) 0 else word, .width = word, .start = 1, .end = mask(word) };
    }
    return out;
}

fn bounded(n: u128) !u64 {
    if (n > math.maxInt(i64)) return error.LayoutTooLarge;
    return @intCast(n);
}

pub fn round(n: u64, alignment: u32) !u64 {
    return bounded(mem.alignForward(u64, n, alignment));
}

pub fn array(elem: Layout, len: u64) !Layout {
    const all = try elem.extent().times(len);
    return .{
        .size = all.size,
        .alignment = all.alignment,
        .niche = if (len == 0) .{} else elem.niche,
        .uninhabited = len != 0 and elem.uninhabited,
    };
}

/// The size rounds up to a power of two, which is also the alignment.
/// `packed` keeps the size of the array when its length is no power of two.
pub fn vector(elem: Layout, len: u64, is_packed: bool) !Layout {
    const size = (try array(elem, len)).size;
    if (elem.class != .scalar or size == 0 or len > 1 << 15) return error.UnsupportedVector;
    if (is_packed and !math.isPowerOfTwo(len)) return .{ .size = size, .alignment = elem.alignment, .class = .vector };
    const whole = math.ceilPowerOfTwoAssert(u64, size);
    return .{ .size = whole, .alignment = @intCast(whole), .class = .vector };
}

pub fn validate(r: Repr) !void {
    if (r.scalable or r.simd) return error.UnsupportedVector;
    for ([_]u32{ r.pack orelse 1, r.alignment orelse 1 }) |v| {
        if (!math.isPowerOfTwo(v) or v > 1 << 29) return error.InvalidAlignment;
    }
}

const Order = struct {
    fields: []const Layout,
    pack: ?u32,
    largest: u128 = 0,
    strongest: u32 = 1,
    end: bool = false,
    /// Small fields go first, beside the tag that precedes them.
    prefix: bool = false,

    const small = 16;

    fn rank(o: Order, f: Layout) usize {
        if (o.pack) |p| return @ctz(@min(p, f.alignment));
        const effective = @ctz(@max(f.size, @as(u64, f.alignment)));
        if (o.largest == 0) return effective;
        if (!o.end) return @min(effective, @ctz(o.strongest));
        return if (f.niche.count() == o.largest) @ctz(f.alignment) else effective;
    }

    fn ordered(o: Order, n: usize) bool {
        if (n < 2) return true;
        for (1..n) |i| if (o.before(i, i - 1)) return false;
        return true;
    }

    fn arrange(o: Order, order: []usize) void {
        if (order.len > small and o.largest == 0) return o.byRank(order);
        for (order, 0..) |*i, k| i.* = k;
        mem.sort(usize, order, o, Order.before);
    }

    // Without niches the rank is the entire key. Scatter in source order to
    // keep the same offsets as a stable comparison sort, including ties.
    fn byRank(o: Order, order: []usize) void {
        var next: [64]usize = @splat(0);
        for (o.fields[0..order.len]) |f| next[o.bucket(f)] += 1;
        var start: usize = 0;
        for (&next) |*n| {
            const count = n.*;
            n.* = start;
            start += count;
        }
        for (o.fields[0..order.len], 0..) |f, i| {
            const at = &next[o.bucket(f)];
            order[at.*] = i;
            at.* += 1;
        }
    }

    fn bucket(o: Order, f: Layout) usize {
        const slot = o.rank(f);
        return if (o.prefix) slot else 63 - slot;
    }

    fn before(o: Order, i: usize, j: usize) bool {
        const x = o.fields[i];
        const y = o.fields[j];
        if (o.rank(x) != o.rank(y)) return (o.rank(x) > o.rank(y)) != o.prefix;
        const a = x.niche;
        const b = y.niche;
        const m = a.count();
        const n = b.count();
        if (o.prefix) return m < n;
        if (m != n) return if (o.end) m < n else m > n;
        if (m != 0) {
            if (!o.end) return a.offset < b.offset;
            return x.size - a.offset - a.width > y.size - b.offset - b.width;
        }
        return false;
    }
};

pub fn record(a: A, fields: []const Layout, r: Repr) !Layout {
    return arrange(a, fields, r, .sized);
}

/// A struct whose last field may lose its size. The offsets of the other fields do not depend on it.
pub fn unsizable(a: A, fields: []const Layout, r: Repr) !Layout {
    return arrange(a, fields, r, .unsizable);
}

/// The fields of a variant that follow a tag of `size` bytes.
pub fn prefixed(a: A, fields: []const Layout, r: Repr, size: u64, alignment: u32) !Layout {
    return arrange(a, fields, r, .{ .prefixed = .{ .size = size, .alignment = alignment } });
}

const Kind = union(enum) { sized, unsizable, prefixed: struct { size: u64, alignment: u32 } };

fn arrange(a: A, fields: []const Layout, r: Repr, kind: Kind) !Layout {
    try validate(r);
    var by = Order{ .fields = fields, .pack = r.pack, .prefix = kind == .prefixed };
    for (fields[0 .. fields.len - @intFromBool(kind == .unsizable and fields.len != 0)]) |f| {
        by.strongest = @max(by.strongest, f.alignment);
        by.largest = @max(by.largest, f.niche.count());
    }
    const front = try place(a, by, r, kind);
    errdefer a.free(front.offsets);
    if (r.c or r.int != null or kind == .unsizable or front.metadata != .none or front.niche.offset == 0) return front;
    const space = front.size - front.niche.offset - front.niche.width;
    if (space == 0) return front;
    // Prefer the end only when it leaves a larger contiguous area for
    // another variant. Ties keep the niche near the start.
    by.end = true;
    const back = try place(a, by, r, kind);
    if (back.niche.offset > @max(space, front.niche.offset)) {
        a.free(front.offsets);
        return back;
    }
    a.free(back.offsets);
    return front;
}

fn place(a: A, by: Order, r: Repr, kind: Kind) !Layout {
    const fields = by.fields;
    var out: Layout = .{ .alignment = r.alignment orelse 1 };
    if (kind == .prefixed) {
        const h = kind.prefixed;
        out.alignment = @max(out.alignment, h.alignment);
        out.size = try round(h.size, h.alignment);
    }
    const offsets = try a.alloc(u64, fields.len);
    errdefer a.free(offsets);
    out.offsets = offsets;
    const tail = fields.len > 0 and fields[fields.len - 1].metadata != .none;
    const prefix = fields.len - @as(usize, @intFromBool(tail or (kind == .unsizable and fields.len != 0)));
    const sorted = if (r.c or r.int != null or by.ordered(prefix)) 0 else prefix;
    var local: [Order.small]usize = undefined;
    const order = if (sorted <= local.len) local[0..sorted] else try a.alloc(usize, sorted);
    defer if (sorted > local.len) a.free(order);
    if (sorted != 0) by.arrange(order);
    var live: usize = 0;
    var first: Layout = .{};
    var second: Layout = .{};
    for (0..fields.len) |j| {
        const i = if (j < sorted) order[j] else j;
        const f = fields[i];
        if (f.metadata != .none and i + 1 != fields.len) return error.UnsizedNonTail;
        const alignment = @min(f.alignment, r.pack orelse f.alignment);
        out.alignment = @max(out.alignment, alignment);
        const at = try round(out.size, alignment);
        offsets[i] = at;
        out.size = try bounded(at + f.size);
        out.metadata = f.metadata;
        out.uninhabited = out.uninhabited or f.uninhabited;
        if (f.niche.count() > out.niche.count() or (by.end and f.niche.count() == by.largest)) {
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
    if (tail or kind == .prefixed) return out;
    if (live == 1 and
        out.size == first.size and
        out.alignment == first.alignment and
        (!r.c or r.transparent or first.class == .pair))
    {
        out.class = first.class;
    }
    if (live == 2 and
        first.class == .scalar and
        second.class == .scalar and
        out.alignment == @max(first.alignment, second.alignment) and
        (r.pack orelse out.alignment) >= out.alignment)
    {
        out.class = .pair;
    }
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

/// The first byte of a struct or union that some field leaves unset, given
/// that no field has such a byte inside itself.
pub fn gap(a: A, whole: Layout, fields: []const Layout, is_union: bool) !?u64 {
    if (whole.metadata != .none) return error.UnsizedValue;
    if (whole.class == .vector) return null;
    if (is_union) {
        for (fields) |f| if (f.size != whole.size) return f.size;
        return null;
    }
    const order = try a.alloc(usize, fields.len);
    defer a.free(order);
    for (order, 0..) |*i, k| i.* = k;
    mem.sortUnstable(usize, order, whole.offsets, struct {
        fn before(offsets: []const u64, x: usize, y: usize) bool {
            return offsets[x] < offsets[y];
        }
    }.before);
    var end: u64 = 0;
    for (order) |i| {
        if (fields[i].size == 0) continue;
        if (whole.offsets[i] != end) return end;
        end += fields[i].size;
    }
    return if (end == whole.size) null else end;
}

test "rust.layout rank groups keep source order and need no scratch when ordered" {
    const t = std.testing;
    var fields: [72]Layout = undefined;
    const set = [_]Layout{
        primitive(.u8, 8),                primitive(.u64, 8), primitive(.u16, 8),
        try array(primitive(.u8, 8), 16), .{},                primitive(.u32, 8),
    };
    for (&fields, 0..) |*f, i| f.* = set[i % set.len];
    for ([_]?u32{ null, 1, 2, 4, 8 }) |pack| {
        for ([_]bool{ false, true }) |prefix| {
            const by: Order = .{ .fields = &fields, .pack = pack, .prefix = prefix };
            var expected: [fields.len]usize = undefined;
            for (&expected, 0..) |*slot, i| slot.* = i;
            mem.sort(usize, &expected, by, Order.before);
            var actual: [fields.len]usize = undefined;
            by.arrange(&actual);
            try t.expectEqualSlices(usize, &expected, &actual);
        }
    }
    @memset(&fields, primitive(.u32, 8));
    var room: [fields.len * @sizeOf(u64)]u8 align(@alignOf(u64)) = undefined;
    var fixed = std.heap.FixedBufferAllocator.init(&room);
    const result = try record(fixed.allocator(), &fields, .{});
    for (result.offsets, 0..) |offset, i| try t.expectEqual(i * 4, offset);
}

test "rust.layout oracle A through S and overflow" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const byte = primitive(.u8, 8);
    const word = primitive(.u32, 8);
    const wide = primitive(.u64, 8);
    const fields = &[_]Layout{ byte, wide, primitive(.u16, 8) };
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
    const f = try vector(word, 4, false);
    try t.expectEqual(16, f.size);
    try t.expectEqual(16, f.alignment);
    const k = try record(a, &.{ byte, try array(byte, 8), word }, .{});
    try t.expectEqualSlices(u64, &.{ 12, 0, 8 }, k.offsets);
    const l = try record(a, &.{ byte, primitive(.bool, 8), primitive(.u16, 8) }, .{});
    try t.expectEqualSlices(u64, &.{ 2, 3, 0 }, l.offsets);
    const flag = primitive(.bool, 8);
    const half = primitive(.u16, 8);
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
    const address = pointer(true, .none, 8);
    // rustc's offsets for `struct S<T: ?Sized> { .., e: T }`.
    for ([_]Example{
        .{ .fields = &.{ byte, word, flag, half, wide }, .offsets = &.{ 7, 0, 6, 4, 8 }, .size = 16, .alignment = 8 },
        .{ .fields = &.{ byte, word, flag, half, byte }, .offsets = &.{ 7, 0, 6, 4, 8 }, .size = 12, .alignment = 4 },
        .{ .fields = &.{ byte, word }, .offsets = &.{ 0, 4 }, .size = 8, .alignment = 4 },
        .{ .fields = &.{ byte, flag }, .offsets = &.{ 0, 1 }, .size = 2, .alignment = 1 },
        .{
            .fields = &.{ flag, byte, address, word, flag },
            .offsets = &.{ 12, 13, 0, 8, 14 },
            .size = 16,
            .alignment = 8,
        },
        .{
            .fields = &.{ flag, byte, address, word, primitive(.u128, 8) },
            .offsets = &.{ 12, 13, 0, 8, 16 },
            .size = 32,
            .alignment = 16,
        },
    }) |example| {
        const result = try unsizable(a, example.fields, .{});
        try t.expectEqualSlices(u64, example.offsets, result.offsets);
        try t.expectEqual(example.size, result.size);
        try t.expectEqual(example.alignment, result.alignment);
    }
    try t.expectError(error.LayoutTooLarge, array(wide, 1 << 60));
}

test {
    _ = shapes;
    _ = @import("query.zig");
    _ = variants_api;
}
