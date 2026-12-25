//! Enum layout: the smaller of a tag before every variant and a tag stored in
//! the invalid values of the largest variant. Bits match rustc, so that values
//! can cross a boundary with code it compiled.
const std = @import("std");
const layout = @import("mod.zig");
const Repr = @import("../types/query.zig").Adt.Repr;
const A = std.mem.Allocator;
const Layout = layout.Layout;
const Niche = layout.Niche;

/// One variant's fields in declaration order, and its discriminant.
pub const Variant = struct {
    fields: []const Layout,
    discriminant: i128,

    fn uninhabited(v: Variant) bool {
        return for (v.fields) |f| {
            if (f.uninhabited) break true;
        } else false;
    }

    /// No value of the enum needs room or a tag for it.
    fn absent(v: Variant) bool {
        if (!v.uninhabited()) return false;
        return for (v.fields) |f| {
            if (f.size != 0) break false;
        } else true;
    }
};

pub fn enumeration(a: A, variants: []const Variant, r: Repr) !Layout {
    try layout.validate(r);
    if (r.pack != null) return error.PackedEnum;
    for (variants) |v| for (v.fields) |f| if (f.metadata != .none) return error.UnsizedVariant;
    const fixed = r.c or r.int != null;
    var present: ?usize = null;
    var several = false;
    for (variants, 0..) |v, i| {
        if (!r.c and v.absent()) continue;
        if (present != null) several = true else present = i;
    }
    const first = present orelse {
        var out = layout.known(.never, 8).*;
        out.variants = try a.dupe(Layout, try placed(a, variants, r));
        return out;
    };
    if (!several and !fixed) {
        const all = try placed(a, variants, r);
        var out = all[first];
        out.variants = all;
        out.tag = .{ .single = first };
        return out;
    }
    const direct = try tagged(a, variants, r);
    const packed_ = if (fixed) null else try niched(a, variants, r);
    if (packed_) |n| {
        if (n.size < direct.size or (n.size == direct.size and n.niche.count() > direct.niche.count())) return n;
    }
    return direct;
}

/// The variant that a value of zero bytes would be, if there is one. Its
/// fields may still refuse zero.
pub fn atZero(whole: Layout, variants: []const Variant) ?usize {
    const found = switch (whole.tag) {
        .none => return null,
        .single => |i| i,
        .direct => |width| for (variants, 0..) |v, i| {
            if (@as(u128, @bitCast(v.discriminant)) & layout.mask(width) == 0) break i;
        } else return null,
        .niche => |n| blk: {
            const step = (0 -% n.value) & layout.mask(n.width);
            break :blk if (step <= n.last - n.first) n.first + @as(usize, @intCast(step)) else n.payload;
        },
    };
    return if (variants[found].uninhabited()) null else found;
}

fn placed(a: A, variants: []const Variant, r: Repr) ![]Layout {
    const out = try a.alloc(Layout, variants.len);
    for (variants, out) |v, *l| l.* = try layout.record(a, v.fields, r);
    return out;
}

fn shift(a: A, l: *Layout, by: u64) !void {
    const offsets = try a.dupe(u64, l.offsets);
    for (offsets) |*o| o.* += by;
    l.offsets = offsets;
    l.size += by;
}

fn niched(a: A, variants: []const Variant, r: Repr) !?Layout {
    const all = try placed(a, variants, r);
    var alignment: u32 = 1;
    var largest: usize = 0;
    for (all, 0..) |v, i| {
        alignment = @max(alignment, v.alignment);
        if (v.size >= all[largest].size) largest = i;
    }
    var first: ?usize = null;
    var last: usize = 0;
    for (variants, 0..) |v, i| {
        if (i == largest or v.absent()) continue;
        if (first == null) first = i;
        last = i;
    }
    // Indices between the ends use up a value even when they need none.
    const count = last - (first orelse return null) + 1;
    const niche = all[largest].niche;
    const kept = niche.reserve(count) orelse return null;
    const size = try layout.round(all[largest].size, alignment);
    var alone = size == all[largest].size and alignment == all[largest].alignment;
    for (all, 0..) |*v, i| {
        if (i == largest) continue;
        v.niche = .{};
        if (v.size != 0) alone = false;
        if (v.size <= niche.offset) continue;
        const at = try layout.round(niche.offset + niche.width, v.alignment);
        if (at + v.size > size) return null;
        try shift(a, v, at);
        v.class = .aggregate;
    }
    return .{
        .size = size,
        .alignment = alignment,
        .class = if (alone) all[largest].class else .aggregate,
        .niche = kept.rest,
        .tag = .{ .niche = .{
            .payload = largest,
            .first = first.?,
            .last = last,
            .offset = niche.offset,
            .width = niche.width,
            .value = kept.value,
        } },
        .variants = all,
        .uninhabited = for (all) |v| {
            if (!v.uninhabited) break false;
        } else true,
    };
}

fn bytes(least: i128, most: u128) u8 {
    for ([_]u8{ 1, 2, 4, 8 }) |n| {
        const bits: u7 = @intCast(@as(u32, n) * 8);
        if (least >= 0) {
            if (most >> bits == 0) return n;
        } else if (least >= -(@as(i128, 1) << (bits - 1)) and most >> (bits - 1) == 0) return n;
    }
    return 16;
}

fn tagged(a: A, variants: []const Variant, r: Repr) !Layout {
    var least: i128 = 0;
    var most: u128 = 0;
    for (variants) |v| {
        if (!r.c and v.uninhabited()) continue;
        least = @min(least, v.discriminant);
        if (v.discriminant > 0) most = @max(most, @as(u128, @intCast(v.discriminant)));
    }
    const needed = bytes(least, most);
    const min: u8 = if (r.int) |p| @intCast(layout.primitive(p, 8).size) else @max(needed, if (r.c) @as(u8, 4) else 1);
    var prefix: u32 = min;
    if (r.c) {
        for (variants) |v| {
            for (v.fields) |f| {
                prefix = @max(prefix, f.alignment);
            }
        }
    }
    const all = try a.alloc(Layout, variants.len);
    var size: u64 = 0;
    var alignment: u32 = 1;
    var room: u32 = 256;
    for (variants, all) |v, *l| {
        l.* = try layout.prefixed(a, v.fields, r, min, prefix);
        size = @max(size, l.size);
        alignment = @max(alignment, l.alignment);
        var at: ?usize = null;
        for (v.fields, l.offsets, 0..) |f, o, i| {
            if (f.size == 0 and f.alignment == 1) continue;
            if (at == null or o < l.offsets[at.?] or (o == l.offsets[at.?] and f.size == 0)) at = i;
        }
        if (at) |i| room = @min(room, v.fields[i].alignment);
    }
    size = try layout.round(size, alignment);
    // The tag grows into padding that every variant leaves.
    const width: u8 = if (r.c or r.int != null or room > 16) min else @intCast(@max(min, @min(room, 8)));
    if (width > min) {
        for (all) |*l| {
            const offsets = try a.dupe(u64, l.offsets);
            for (offsets) |*o| o.* = @max(o.*, width);
            l.offsets = offsets;
            l.size = @max(l.size, width);
        }
    }
    const values = try a.alloc(u128, variants.len);
    defer a.free(values);
    var n: usize = 0;
    for (variants) |v| {
        if (r.c or !v.uninhabited()) {
            values[n] = @as(u128, @bitCast(v.discriminant)) & layout.mask(width);
            n += 1;
        }
    }
    var class: layout.Class = if (width == size) .scalar else .aggregate;
    if (class != .scalar) pair: {
        var common: ?struct { at: u64, size: u64 } = null;
        for (variants, all) |v, l| {
            var found = false;
            for (v.fields, l.offsets) |f, o| {
                if (f.size == 0) continue;
                if (found or f.class != .scalar) break :pair;
                found = true;
                if (common) |c| if (c.at != o or c.size != f.size) break :pair;
                common = .{ .at = o, .size = f.size };
            }
        }
        const c = common orelse break :pair;
        if (c.at == try layout.round(width, @intCast(c.size)) and
            alignment == @max(width, c.size) and
            size == try layout.round(c.at + c.size, alignment))
        {
            class = .pair;
        }
    }
    var uninhabited = true;
    for (all) |v| uninhabited = uninhabited and v.uninhabited;
    return .{
        .size = size,
        .alignment = alignment,
        .class = class,
        .niche = try smallest(values[0..n], width),
        .tag = .{ .direct = width },
        .variants = all,
        .uninhabited = uninhabited,
    };
}

/// The shortest wrapping range that holds every tag leaves the largest niche.
fn smallest(values: []u128, width: u8) !Niche {
    const max = layout.mask(width);
    if (values.len == 0) return .{ .width = width, .start = 0, .end = 0 };
    std.mem.sortUnstable(u128, values, {}, std.sort.asc(u128));
    var best: Niche = .{ .width = width, .start = values[0], .end = values[values.len - 1] };
    if (best.end - best.start <= (max >> 1) + 1) return best;
    for (values[0 .. values.len - 1], values[1..]) |end, start| {
        if (end != start and (end -% start) & max < (best.end -% best.start) & max) {
            best = .{ .width = width, .start = start, .end = end };
        }
    }
    return best;
}

test "rust.layout enums match rustc" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const p = struct {
        fn p(x: @import("../types/ty.zig").Prim) Layout {
            return layout.primitive(x, 8);
        }
    }.p;
    const b = p(.u8);
    const h = p(.u16);
    const w = p(.u32);
    const d = p(.u64);
    const ref = layout.pointer(true, .none, 8);
    const nonzero: Layout = .{
        .size = 4,
        .alignment = 4,
        .class = .scalar,
        .niche = .{ .width = 4, .start = 1, .end = 0xffffffff },
    };
    const never = p(.never);
    const Case = struct {
        variants: []const []const Layout,
        repr: Repr = .{},
        size: u64,
        alignment: u32,
        offsets: []const []const u64,
        option: u64,
    };
    // Sizes and offsets printed by rustc 1.102.0-nightly (5f4effd57).
    for ([_]Case{
        .{
            .variants = &.{ &.{ b, w }, &.{h}, &.{} },
            .size = 8,
            .alignment = 4,
            .offsets = &.{ &.{ 1, 4 }, &.{2}, &.{} },
            .option = 8,
        },
        .{
            .variants = &.{ &.{ p(.bool), w }, &.{b}, &.{} },
            .size = 8,
            .alignment = 4,
            .offsets = &.{ &.{ 1, 4 }, &.{1}, &.{} },
            .option = 8,
        },
        .{
            .variants = &.{ &.{}, &.{p(.bool)}, &.{} },
            .size = 1,
            .alignment = 1,
            .offsets = &.{ &.{}, &.{0}, &.{} },
            .option = 1,
        },
        .{
            .variants = &.{ &.{ d, p(.bool) }, &.{w}, &.{ b, h } },
            .size = 16,
            .alignment = 8,
            .offsets = &.{ &.{ 8, 1 }, &.{4}, &.{ 1, 2 } },
            .option = 16,
        },
        .{
            .variants = &.{ &.{b}, &.{ b, h, b }, &.{try layout.array(b, 3)} },
            .size = 6,
            .alignment = 2,
            .offsets = &.{ &.{1}, &.{ 1, 4, 2 }, &.{1} },
            .option = 6,
        },
        .{
            .variants = &.{ &.{ ref, b }, &.{b}, &.{w} },
            .size = 16,
            .alignment = 8,
            .offsets = &.{ &.{ 8, 1 }, &.{1}, &.{4} },
            .option = 16,
        },
        .{
            .variants = &.{ &.{ w, b }, &.{d} },
            .repr = .{ .int = .u8 },
            .size = 16,
            .alignment = 8,
            .offsets = &.{ &.{ 4, 8 }, &.{8} },
            .option = 16,
        },
        .{
            .variants = &.{ &.{ b, w }, &.{h} },
            .repr = .{ .c = true },
            .size = 12,
            .alignment = 4,
            .offsets = &.{ &.{ 4, 8 }, &.{4} },
            .option = 12,
        },
        .{
            .variants = &.{ &.{ nonzero, w }, &.{w}, &.{} },
            .size = 12,
            .alignment = 4,
            .offsets = &.{ &.{ 8, 4 }, &.{4}, &.{} },
            .option = 12,
        },
        .{ .variants = &.{ &.{never}, &.{w} }, .size = 4, .alignment = 4, .offsets = &.{ &.{0}, &.{0} }, .option = 8 },
        .{
            .variants = &.{ &.{ never, b }, &.{w} },
            .size = 8,
            .alignment = 4,
            .offsets = &.{ &.{ 1, 1 }, &.{4} },
            .option = 8,
        },
        .{
            .variants = &.{ &.{ w, p(.char) }, &.{ b, b }, &.{} },
            .size = 8,
            .alignment = 4,
            .offsets = &.{ &.{ 4, 0 }, &.{ 4, 5 }, &.{} },
            .option = 8,
        },
        .{
            .variants = &.{ &.{ b, d, h }, &.{ h, b, p(.bool) } },
            .size = 16,
            .alignment = 8,
            .offsets = &.{ &.{ 1, 8, 2 }, &.{ 4, 1, 2 } },
            .option = 16,
        },
    }, 0..) |c, k| {
        errdefer std.debug.print("case {d}\n", .{k});
        const variants = try a.alloc(Variant, c.variants.len);
        for (c.variants, variants, 0..) |fields, *v, i| v.* = .{ .fields = fields, .discriminant = @intCast(i) };
        const l = try enumeration(a, variants, c.repr);
        try t.expectEqual(c.size, l.size);
        try t.expectEqual(c.alignment, l.alignment);
        for (c.offsets, l.variants) |want, v| try t.expectEqualSlices(u64, want, v.offsets);
        const option = try enumeration(
            a,
            &.{ .{ .fields = &.{}, .discriminant = 0 }, .{ .fields = &.{l}, .discriminant = 1 } },
            .{},
        );
        try t.expectEqual(c.option, option.size);
    }
    // The bits of `None` and of a nested `None`, from the same compiler.
    const Bits = struct { info: Layout, none: u128, nested: u128 };
    const two = try enumeration(
        a,
        &.{ .{ .fields = &.{}, .discriminant = 0 }, .{ .fields = &.{p(.bool)}, .discriminant = 1 } },
        .{},
    );
    const four = try enumeration(
        a,
        &.{
            .{ .fields = &.{}, .discriminant = 0 },
            .{ .fields = &.{p(.bool)}, .discriminant = 1 },
            .{ .fields = &.{}, .discriminant = 2 },
            .{ .fields = &.{}, .discriminant = 3 },
        },
        .{},
    );
    const ordering = try enumeration(
        a,
        &.{
            .{ .fields = &.{}, .discriminant = -1 }, .{ .fields = &.{}, .discriminant = 0 },
            .{ .fields = &.{}, .discriminant = 1 },
        },
        .{ .int = .i8 },
    );
    try t.expectEqual(2, four.tag.niche.value);
    try t.expectEqual(3, four.tag.niche.last);
    for ([_]Bits{
        .{ .info = p(.bool), .none = 2, .nested = 0xff },
        .{ .info = two, .none = 0xff, .nested = 0xfe },
        .{ .info = four, .none = 0xff, .nested = 0xfe },
        .{ .info = p(.char), .none = 0xffffffff, .nested = 0xfffffffe },
        .{ .info = ordering, .none = 0xfe, .nested = 2 },
    }) |c| {
        var l = c.info;
        for ([_]u128{ c.none, c.nested }) |want| {
            l = try enumeration(
                a,
                &.{ .{ .fields = &.{}, .discriminant = 0 }, .{ .fields = &.{l}, .discriminant = 1 } },
                .{},
            );
            try t.expectEqual(want, l.tag.niche.value);
        }
    }
    const wide = try enumeration(
        a,
        &.{
            .{ .fields = &.{}, .discriminant = 5 },  .{ .fields = &.{}, .discriminant = 300 },
            .{ .fields = &.{}, .discriminant = -1 },
        },
        .{},
    );
    try t.expectEqual(2, wide.size);
}
