//! Lists of small tagged values without the room that their largest variant would need, for what is written once and
//! then only read from its start to its end. A value is its tags and the fields of its variants, byte after byte. The
//! types say how to read, so nothing in the bytes does. What a value points at follows it. Most numbers are small, and
//! such a one is a single byte.
const std = @import("std");
const shape = @import("shape.zig");
const A = std.mem.Allocator;
const math = std.math;
const meta = std.meta;
const testing = std.testing;

/// Whether a field is a byte where it has its default: most places have no path.
fn elided(comptime T: type, comptime name: []const u8) bool {
    return @sizeOf(@FieldType(T, name)) >= 8 and default(T, name) != null;
}

fn default(comptime T: type, comptime name: []const u8) ?@FieldType(T, name) {
    const x = @typeInfo(T).@"struct";
    return x.field_attrs[meta.fieldIndex(T, name).?].defaultValue(@FieldType(T, name));
}

/// `std.meta.eql`, but an empty list is one wherever it lies: equal values have the same bytes.
fn alike(comptime T: type, x: T, y: T) bool {
    if (comptime !points(T)) return meta.eql(x, y);
    switch (@typeInfo(T)) {
        .pointer => |p| if (p.size == .slice)
            return x.len == y.len and (x.len == 0 or x.ptr == y.ptr)
        else
            return x == y,
        .optional => |o| return if (x) |a| if (y) |b| alike(o.child, a, b) else false else y == null,
        .@"struct" => {
            inline for (comptime meta.fieldNames(T)) |name| {
                if (!alike(@FieldType(T, name), @field(x, name), @field(y, name))) return false;
            }
            return true;
        },
        else => return meta.eql(x, y),
    }
}

/// Whether a `T` has anything behind it.
fn points(comptime T: type) bool {
    return switch (@typeInfo(T)) {
        .pointer => true,
        .optional => |x| points(x.child),
        .@"struct", .@"union" => for (meta.fieldNames(T)) |name| {
            if (points(@FieldType(T, name))) break true;
        } else false,
        else => false,
    };
}

/// Checked builds put this before each list and each value behind a pointer, so that a reader which is out of step
/// stops there.
pub const marked = std.debug.runtime_safety;

fn mark(comptime T: type) u32 {
    return @truncate(shape.one(T));
}

/// Whether a number of this type is written by its size. A type whose numbers are large says so with `scattered`.
fn counted(comptime T: type) bool {
    return switch (@typeInfo(T)) {
        .int => |x| x.signedness == .unsigned and x.bits > 16,
        .@"enum" => |x| @bitSizeOf(x.tag_type) > 16 and !@hasDecl(T, "scattered"),
        else => false,
    };
}

/// A byte below these is the number. After them it follows in two bytes, or whole.
const Long = enum(u8) { half = 254, whole = 255 };

/// Whether `By`, a pointer or `void`, gives a `T` another number.
fn moves(comptime By: type, comptime T: type) bool {
    return By != void and meta.Child(By).moves(T);
}

pub const Writer = WriterBy(void);

/// With `by`, a pointer to a value with `moves(T)` and `out(T, x)`, the bytes hold `out(T, x)` for each such `x`.
pub fn WriterBy(comptime By: type) type {
    return struct {
        const W = @This();
        by: By,
        a: A,
        /// For `Reader`.
        bytes: std.ArrayList(u8) = .empty,

        pub fn all(w: *W, items: anytype) A.Error!void {
            @setEvalBranchQuota(20_000);
            const T = meta.Elem(@TypeOf(items));
            try w.note(T);
            if (comptime points(T)) {
                for (items) |*x| try w.next(T, x);
                return;
            }
            try w.bytes.ensureUnusedCapacity(
                w.a,
                math.mul(usize, items.len, comptime most(T)) catch return error.OutOfMemory,
            );
            var at = w.bytes.items.ptr + w.bytes.items.len;
            for (items) |*x| w.value(&at, T, x);
            w.bytes.items.len = at - w.bytes.items.ptr;
        }

        fn note(w: *W, comptime T: type) A.Error!void {
            if (marked) try w.bytes.appendSlice(w.a, std.mem.asBytes(&mark(T)));
        }

        pub fn one(w: *W, comptime T: type, x: *const T) A.Error!void {
            try w.note(T);
            try w.next(T, x);
        }

        fn next(w: *W, comptime T: type, x: *const T) A.Error!void {
            @setEvalBranchQuota(20_000);
            {
                try w.bytes.ensureUnusedCapacity(w.a, comptime most(T));
                var at = w.bytes.items.ptr + w.bytes.items.len;
                w.value(&at, T, x);
                w.bytes.items.len = at - w.bytes.items.ptr;
            }
            if (comptime points(T)) try w.behind(T, x);
        }

        fn behind(w: *W, comptime T: type, v: *const T) A.Error!void {
            switch (@typeInfo(T)) {
                .pointer => |p| if (p.size == .slice) try w.all(v.*) else try w.one(p.child, v.*),
                .optional => |x| if (v.*) |*inner| try w.behind(x.child, inner),
                .@"struct" => inline for (comptime meta.fieldNames(T)) |name|
                    if (comptime points(@FieldType(T, name))) try w.behind(@FieldType(T, name), &@field(v, name)),
                .@"union" => switch (v.*) {
                    inline else => |*x| if (comptime points(meta.Child(@TypeOf(x))))
                        try w.behind(meta.Child(@TypeOf(x)), x),
                },
                else => comptime unreachable,
            }
        }

        /// The bytes of a value at most: `value` does not look for room.
        fn most(comptime T: type) usize {
            return switch (@typeInfo(T)) {
                .void => 0,
                .optional => |x| 1 + most(x.child),
                .array => |x| if (points(x.child))
                    @compileError("no array of " ++ @typeName(x.child) ++ " can be squeezed")
                else
                    x.len * most(x.child),
                .@"struct" => |x| if (x.layout == .@"packed") @sizeOf(T) else sum: {
                    var n: usize = 0;
                    for (meta.fieldNames(T)) |name| n += @intFromBool(elided(T, name)) + most(@FieldType(T, name));
                    break :sum n;
                },
                .@"union" => largest: {
                    var n: usize = 0;
                    for (meta.fieldNames(T)) |name| n = @max(n, most(@FieldType(T, name)));
                    break :largest @sizeOf(meta.Tag(T)) + n;
                },
                .bool, .int, .@"enum" => @sizeOf(T) + @as(usize, @intFromBool(counted(T))),
                .pointer => |p| if (p.size == .slice) most(u32) else 0,
                else => @compileError("no list of " ++ @typeName(T) ++ " can be squeezed"),
            };
        }

        inline fn put(at: *[*]u8, comptime T: type, v: T) void {
            @setRuntimeSafety(false);
            @as(*align(1) T, @ptrCast(at.*)).* = v;
            at.* += @sizeOf(T);
        }

        inline fn count(at: *[*]u8, comptime T: type, v: T) void {
            if (v < @backingInt(Long.half)) return put(at, u8, @intCast(v));
            if (v <= math.maxInt(u16)) {
                put(at, u8, @backingInt(Long.half));
                return put(at, u16, @intCast(v));
            }
            put(at, u8, @backingInt(Long.whole));
            put(at, T, v);
        }

        inline fn value(w: *const W, at: *[*]u8, comptime T: type, v: *const T) void {
            if (comptime moves(By, T)) return put(at, T, w.by.out(T, v.*));
            switch (@typeInfo(T)) {
                .void => {},
                .bool, .int => if (comptime counted(T)) count(at, T, v.*) else put(at, T, v.*),
                .pointer => |p| if (p.size == .slice) count(at, u32, @intCast(v.len)),
                .@"enum" => {
                    const Number = @Int(.unsigned, @sizeOf(T) * 8);
                    if (comptime counted(T)) count(at, Number, @backingInt(v.*)) else put(at, Number, @backingInt(v.*));
                },
                .array => |x| for (v) |*inner| w.value(at, x.child, inner),
                .optional => |x| {
                    put(at, bool, v.* != null);
                    if (v.*) |*inner| w.value(at, x.child, inner);
                },
                .@"struct" => |x| if (x.layout == .@"packed")
                    put(at, T, v.*)
                else inline for (comptime meta.fieldNames(T)) |name| {
                    const field = &@field(v, name);
                    const same = if (comptime elided(T, name))
                        alike(@FieldType(T, name), field.*, comptime default(T, name).?)
                    else
                        false;
                    if (comptime elided(T, name)) put(at, bool, same);
                    if (!same) w.value(at, @FieldType(T, name), field);
                },
                .@"union" => {
                    const Tag = meta.Tag(T);
                    put(at, @Int(.unsigned, @sizeOf(Tag) * 8), @backingInt(meta.activeTag(v.*)));
                    switch (v.*) {
                        inline else => |*x| w.value(at, meta.Child(@TypeOf(x)), x),
                    }
                },
                else => comptime unreachable,
            }
        }
    };
}

/// Reads what a `Writer` of this process made. Nothing in here is checked: an instance opens a graph with this.
pub const Reader = ReaderBy(void);

/// `by.in(T, x)` takes back what `out` gave.
pub fn ReaderBy(comptime By: type) type {
    return struct {
        const R = @This();
        by: By,
        bytes: []const u8,

        /// The bytes do not go on with the type that was asked for: whoever wrote them wrote something else.
        pub const Error = A.Error || error{OutOfStep};

        /// A `T` that the writer was given by `one`, with what it points at in the memory of `a`.
        pub fn one(r: *R, a: A, comptime T: type) Error!T {
            try r.note(T);
            return r.next(a, T);
        }

        fn note(r: *R, comptime T: type) error{OutOfStep}!void {
            if (!marked) return;
            if (r.bytes.len < 4 or
                std.mem.readInt(u32, r.bytes[0..4], @import("builtin").cpu.arch.endian()) != comptime mark(T))
            {
                return error.OutOfStep;
            }
            r.bytes = r.bytes[4..];
        }

        fn next(r: *R, a: A, comptime T: type) Error!T {
            var out: [1]T = undefined;
            r.values(T, &out);
            if (comptime points(T)) try r.behind(a, T, &out[0]);
            return out[0];
        }

        fn behind(r: *R, a: A, comptime T: type, v: *T) Error!void {
            @setEvalBranchQuota(20_000);
            switch (@typeInfo(T)) {
                .pointer => |p| if (p.size == .slice) {
                    const out = try a.alloc(p.child, v.len);
                    if (comptime points(p.child)) {
                        try r.note(p.child);
                        for (out) |*x| x.* = try r.next(a, p.child);
                    } else try r.all(p.child, out);
                    v.* = out;
                } else {
                    const out = try a.create(p.child);
                    out.* = try r.one(a, p.child);
                    v.* = out;
                },
                .optional => |x| if (v.*) |*inner| try r.behind(a, x.child, inner),
                .@"struct" => inline for (comptime meta.fieldNames(T)) |name|
                    if (comptime points(@FieldType(T, name))) try r.behind(a, @FieldType(T, name), &@field(v, name)),
                .@"union" => switch (v.*) {
                    inline else => |*x| if (comptime points(meta.Child(@TypeOf(x))))
                        try r.behind(a, meta.Child(@TypeOf(x)), x),
                },
                else => comptime unreachable,
            }
        }

        /// Without what the values point at. `out` has the types and lengths, in order, that the writer was given.
        pub fn all(r: *R, comptime T: type, out: []T) error{OutOfStep}!void {
            try r.note(T);
            r.values(T, out);
        }

        fn values(r: *R, comptime T: type, out: []T) void {
            @setEvalBranchQuota(20_000);
            var at = r.bytes.ptr;
            for (out) |*x| r.value(&at, T, x);
            r.bytes = r.bytes[at - r.bytes.ptr ..];
        }

        inline fn take(at: *[*]const u8, comptime T: type) T {
            @setRuntimeSafety(false);
            defer at.* += @sizeOf(T);
            return @as(*align(1) const T, @ptrCast(at.*)).*;
        }

        inline fn count(at: *[*]const u8, comptime T: type) T {
            const first = take(at, u8);
            if (first < @backingInt(Long.half)) return first;
            return if (first == @backingInt(Long.half)) take(at, u16) else take(at, T);
        }

        /// Writes into place: these values are large, and each lies in another.
        inline fn value(r: *const R, at: *[*]const u8, comptime T: type, to: *T) void {
            @setRuntimeSafety(false);
            if (comptime moves(By, T)) {
                to.* = r.by.in(T, take(at, T));
                return;
            }
            switch (@typeInfo(T)) {
                .void => {},
                .bool, .int => to.* = if (comptime counted(T)) count(at, T) else take(at, T),
                // `behind` gives it a place. Until then it is some address and not `undefined`, which can be zero: an
                // optional pointer would be absent, and what it points at would be read as the next value.
                .pointer => |p| {
                    const nowhere: [*]p.child = @ptrFromInt(@alignOf(p.child));
                    to.* = if (p.size == .slice) nowhere[0..count(at, u32)] else &nowhere[0];
                },
                .@"enum" => |x| {
                    const Number = @Int(.unsigned, @sizeOf(T) * 8);
                    to.* = @fromBackingInt(@as(
                        x.tag_type,
                        @truncate(if (comptime counted(T)) count(at, Number) else take(at, Number)),
                    ));
                },
                .array => |x| for (to) |*inner| r.value(at, x.child, inner),
                .optional => |x| if (take(at, bool)) {
                    if (@typeInfo(x.child) == .pointer) {
                        var known: x.child = undefined;
                        r.value(at, x.child, &known);
                        to.* = known;
                        return;
                    }
                    to.* = @as(x.child, undefined);
                    r.value(at, x.child, &to.*.?);
                } else {
                    to.* = null;
                },
                .@"struct" => |x| if (x.layout == .@"packed") {
                    to.* = take(at, T);
                } else inline for (comptime meta.fieldNames(T)) |name| {
                    const same = if (comptime elided(T, name)) take(at, bool) else false;
                    if (same) {
                        if (comptime elided(T, name)) @field(to, name) = comptime default(T, name).?;
                    } else r.value(at, @FieldType(T, name), &@field(to, name));
                },
                .@"union" => {
                    const Tag = meta.Tag(T);
                    var tag: Tag = undefined;
                    r.value(at, Tag, &tag);
                    switch (tag) {
                        inline else => |known| {
                            to.* = @unionInit(T, @tagName(known), undefined);
                            r.value(at, @FieldType(T, @tagName(known)), &@field(to, @tagName(known)));
                        },
                    }
                },
                else => comptime unreachable,
            }
        }
    };
}

test "fast.squeeze values of every size come back" {
    const Id = enum(u32) { none = 0, _ };
    const Sum = union(enum) {
        nothing,
        one: Id,
        two: struct { a: u32, b: ?u32, c: bool, d: [3]u16 },
        three: enum { x, y, z },
    };
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    var random: std.Random.DefaultPrng = .init(7);
    const r = random.random();
    const sums = try arena.allocator().alloc(Sum, 4000);
    for (sums) |*s| {
        const n = r.int(u32) >> r.int(u5);
        s.* = switch (r.uintLessThan(u8, 4)) {
            0 => .nothing,
            1 => .{ .one = @fromBackingInt(n) },
            2 => .{ .two = .{
                .a = n,
                .b = if (r.boolean()) ~n else null,
                .c = r.boolean(),
                .d = @splat(@truncate(n)),
            } },
            else => .{ .three = r.enumValue(@FieldType(Sum, "three")) },
        };
    }
    const signed = [_]i32{ 0, -1, math.minInt(i32), math.maxInt(i32) };
    var w: Writer = .{ .by = {}, .a = arena.allocator() };
    try w.all(sums);
    try w.all(&signed);
    var back: Reader = .{ .by = {}, .bytes = w.bytes.items };
    const same = try arena.allocator().alloc(Sum, sums.len);
    try back.all(Sum, same);
    try testing.expectEqualSlices(Sum, sums, same);
    var ints: [signed.len]i32 = undefined;
    try back.all(i32, &ints);
    try testing.expectEqualSlices(i32, &signed, &ints);
    // Each length of a number, at both its ends.
    const edges = [_]u128{ 0, 253, 254, 255, math.maxInt(u16), math.maxInt(u16) + 1, math.maxInt(u128) };
    var counts: Writer = .{ .by = {}, .a = arena.allocator() };
    try counts.all(&edges);
    var numbers: [edges.len]u128 = undefined;
    var counted_back: Reader = .{ .by = {}, .bytes = counts.bytes.items };
    try counted_back.all(u128, &numbers);
    try testing.expectEqualSlices(u128, &edges, &numbers);
    try testing.expectEqual(2 + 3 * 3 + 2 * 17 + if (marked) 4 else 0, counts.bytes.items.len);
    // What holds its default is one byte.
    const Path = struct { from: Id, rest: struct { start: u32 = 0, len: u32 = 0 } = .{} };
    var small: Writer = .{ .by = {}, .a = arena.allocator() };
    try small.all(&[_]Path{
        .{ .from = @fromBackingInt(9) },
        .{ .from = @fromBackingInt(9), .rest = .{ .start = 4 } },
    });
    var paths: [2]Path = undefined;
    var read: Reader = .{ .by = {}, .bytes = small.bytes.items };
    try read.all(Path, &paths);
    try testing.expectEqual(2 + 4 + if (marked) 4 else 0, small.bytes.items.len);
    try testing.expectEqual(4, paths[1].rest.start);
    try testing.expectEqual(0, paths[0].rest.len);
    // An empty list read back lies elsewhere and still has the same bytes.
    const Listed = struct { items: []const u32 = &.{}, n: u8 };
    var first: Writer = .{ .by = {}, .a = arena.allocator() };
    try first.one(Listed, &.{ .items = try arena.allocator().alloc(u32, 0), .n = 1 });
    var listed: Reader = .{ .by = {}, .bytes = first.bytes.items };
    var second: Writer = .{ .by = {}, .a = arena.allocator() };
    try second.one(Listed, &try listed.one(arena.allocator(), Listed));
    var default_list: Writer = .{ .by = {}, .a = arena.allocator() };
    try default_list.one(Listed, &.{ .n = 1 });
    try testing.expectEqualSlices(u8, first.bytes.items, second.bytes.items);
    try testing.expectEqualSlices(u8, first.bytes.items, default_list.bytes.items);
    // Pointers inside pointers, an absent one and an empty list.
    const Deep = struct {
        names: []const []const u32,
        next: ?*const Path,
        kind: union(enum) { none, at: *const u32, some: ?[]const u8 },
    };
    const deep: Deep = .{ .names = &.{ &.{ 1, 2 }, &.{}, &.{3} }, .next = &paths[1], .kind = .{ .at = &8 } };
    var many: Writer = .{ .by = {}, .a = arena.allocator() };
    for (&[_]Deep{
        .{ .names = &.{}, .next = null, .kind = .none },
        deep,
        .{ .names = &.{&.{4}}, .next = &paths[0], .kind = .{ .some = &.{} } },
        .{ .names = &.{}, .next = null, .kind = .{ .some = "ab" } },
    }) |*x| {
        try many.one(Deep, x);
    }
    var again: Reader = .{ .by = {}, .bytes = many.bytes.items };
    const none = try again.one(arena.allocator(), Deep);
    try testing.expect(none.next == null and none.names.len == 0 and none.kind == .none);
    try testing.expectEqualDeep(deep, try again.one(arena.allocator(), Deep));
    const empty = try again.one(arena.allocator(), Deep);
    try testing.expect(empty.next.?.from == paths[0].from and empty.kind.some.?.len == 0);
    try testing.expectEqualStrings("ab", (try again.one(arena.allocator(), Deep)).kind.some.?);
    try testing.expectEqual(0, again.bytes.len);
}
