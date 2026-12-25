//! Finished layouts, each kept once: thousands of types share a few dozen shapes, and a layout has some 200 bytes.
const std = @import("std");
const Layout = @import("mod.zig").Layout;
const A = std.mem.Allocator;

/// `pending`: a layout that is being computed, which a type that holds itself asks for.
pub const Id = enum(u32) { pending = std.math.maxInt(u32), _ };

pub const Shapes = struct {
    list: std.ArrayList(*const Layout) = .empty,
    ids: std.HashMapUnmanaged(Id, void, Context, std.hash_map.default_max_load_percentage) = .empty,

    pub fn at(s: *const Shapes, id: Id) *const Layout {
        return s.list.items[@backingInt(id)];
    }

    /// Copies `l` with all that it points at into `a` when it is new, so it can stand in scratch memory.
    pub fn intern(s: *Shapes, a: A, l: Layout) A.Error!Id {
        const entry = try s.ids.getOrPutContextAdapted(a, &l, Adapted{ .s = s }, .{ .s = s });
        if (entry.found_existing) return entry.key_ptr.*;
        errdefer s.ids.removeByPtr(entry.key_ptr);
        const own = try a.create(Layout);
        own.* = try copy(a, l);
        const id: Id = @fromBackingInt(@as(u32, @intCast(s.list.items.len)));
        try s.list.append(a, own);
        entry.key_ptr.* = id;
        return id;
    }

    const Context = struct {
        s: *const Shapes,

        pub fn hash(c: Context, id: Id) u64 {
            return digest(c.s.at(id));
        }

        pub fn eql(_: Context, x: Id, y: Id) bool {
            return x == y;
        }
    };
    const Adapted = struct {
        s: *const Shapes,

        pub fn hash(_: Adapted, l: *const Layout) u64 {
            return digest(l);
        }

        pub fn eql(c: Adapted, l: *const Layout, id: Id) bool {
            return same(l.*, c.s.at(id).*);
        }
    };
};

fn copy(a: A, l: Layout) A.Error!Layout {
    var own = l;
    own.offsets = try a.dupe(u64, l.offsets);
    const variants = try a.alloc(Layout, l.variants.len);
    for (l.variants, variants) |v, *to| to.* = try copy(a, v);
    own.variants = variants;
    return own;
}

/// Leaves out what seldom tells two layouts apart. `same` reads every field.
fn digest(l: *const Layout) u64 {
    var h: std.hash.Wyhash = .init(l.size);
    mix(&h, l);
    for (l.variants) |*v| mix(&h, v);
    return h.final();
}

fn mix(h: *std.hash.Wyhash, l: *const Layout) void {
    const head = [_]u64{
        l.size,                                 l.alignment,
        @backingInt(l.class),                   @backingInt(l.metadata),
        l.niche.offset,                         l.niche.width,
        @truncate(l.niche.start),               @truncate(l.niche.end),
        @backingInt(std.meta.activeTag(l.tag)), l.offsets.len,
        l.variants.len,
    };
    h.update(std.mem.sliceAsBytes(&head));
    h.update(std.mem.sliceAsBytes(l.offsets));
}

fn same(x: anytype, y: @TypeOf(x)) bool {
    switch (@typeInfo(@TypeOf(x))) {
        .@"struct" => {
            inline for (comptime std.meta.fieldNames(@TypeOf(x))) |name| {
                if (!same(@field(x, name), @field(y, name))) return false;
            }
            return true;
        },
        .pointer => {
            if (x.len != y.len) return false;
            if (x.ptr == y.ptr) return true;
            for (x, y) |m, n| if (!same(m, n)) return false;
            return true;
        },
        else => return std.meta.eql(x, y),
    }
}

test "rust.layout equal layouts are one, and every field tells two apart" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var s: Shapes = .{};
    const part: Layout = .{ .size = 4, .alignment = 4, .offsets = &.{0} };
    const whole: Layout = .{
        .size = 8,
        .alignment = 4,
        .offsets = &.{ 4, 0 },
        .variants = &.{ part, .{} },
        .tag = .{ .direct = 1 },
        .niche = .{ .width = 1, .end = 1 },
    };
    var offsets = [_]u64{ 4, 0 };
    var again = whole;
    again.offsets = &offsets;
    const id = try s.intern(a, again);
    // The caller's memory is no part of what is kept.
    offsets[0] = 9;
    try t.expectEqual(id, try s.intern(a, whole));
    try t.expect(try s.intern(a, again) != id);
    var other: [11]Layout = @splat(whole);
    other[0].size = 12;
    other[1].alignment = 8;
    other[2].class = .pair;
    other[3].metadata = .length;
    other[4].niche.end = @as(u128, 1) << 64;
    other[5].tag = .{ .direct = 2 };
    other[6].tag = .{ .single = 1 };
    other[7].variants = &.{ part, .{ .uninhabited = true } };
    other[8].uninhabited = true;
    other[9].variants = &.{part};
    other[10].variants = &.{ .{ .size = 4, .alignment = 4, .offsets = &.{1} }, .{} };
    for (other, 2..) |l, n| try t.expectEqual(n, @backingInt(try s.intern(a, l)));
    for (other, 2..) |l, n| try t.expectEqual(n, @backingInt(try s.intern(a, l)));
    // Growth of the table moves no layout.
    const held = s.at(id);
    for (100..400) |n| _ = try s.intern(a, .{ .size = n });
    try t.expectEqual(held, s.at(id));
    try t.expectEqualSlices(u64, whole.offsets, held.offsets);
}
