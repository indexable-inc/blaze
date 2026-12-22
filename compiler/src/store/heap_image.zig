//! Typed values with all that they point to, as one file that a later process of the same compiler maps and
//! uses at once. Pointers in the file hold the addresses that they have after mapping, so nothing is decoded,
//! and a page that nobody reads costs nothing. The mapping is private: writes to it stay in the process.
//!
//! The copy is made by type. A type that it cannot follow (`anyopaque`, a function, a union without a tag)
//! does not compile, unless its owner handles it:
//! - `pub const unsaved = .{"field"}`: these fields get their default, or zeros;
//! - `pub fn imaged(self: *const T, w: anytype, at: usize) @TypeOf(w.*).Error!void` fixes the copy at `at` itself.
//! - `pub const pointed = .{"field"}`: other values point to these fields, which stay in place.
//! An allocator becomes the one that `open` is given.
//!
//! The layout is the compiler's own, so the key must hold the compiler's digest.
const std = @import("std");
const dense = @import("dense.zig");
const builtin = @import("builtin");
const publication = @import("publication.zig");
const Io = std.Io;
const A = std.mem.Allocator;

pub const Key = [32]u8;
/// Far from where a system puts programs, stacks and heaps.
const base: usize = 0x2000_0000_0000;
const magic: u64 = 0x31676d49_7a616c42;
const page = std.heap.page_size_max;

const Header = extern struct {
    /// Of all that follows.
    sum: u64 = 0,
    magic: u64 = magic,
    key: Key,
    /// Of the file.
    len: u64,
    root: u64 = 0,
    /// Offsets of the allocators.
    allocators: u64 = 0,
    allocators_len: u64 = 0,
};

/// `Above` holds what the values' own files cannot name. `imaged` finds it in `w.above`.
pub fn Writer(comptime Above: type) type {
    return struct {
        const W = @This();
        pub const Error = A.Error || error{
            /// A pointer to a `pointed` field was met before the value around it.
            ImageOrder,
        };
        const Origin = struct { address: usize, len: usize, type: usize };
        const Task = struct { fix: *const fn (*W, usize) Error!void, at: usize, count: usize, stride: usize };

        a: A,
        above: Above,
        bytes: std.ArrayListAligned(u8, .fromByteUnits(page)) = .empty,
        seen: std.AutoHashMapUnmanaged(Origin, usize) = .empty,
        tasks: std.ArrayList(Task) = .empty,
        allocators: std.ArrayList(u64) = .empty,

        fn address(at: usize) usize {
            return base + at;
        }

        fn identity(comptime T: type) usize {
            const Unique = struct {
                const Of = T;
                var byte: u8 = 0;
            };
            return @intFromPtr(&Unique.byte);
        }

        /// Room for `n` bytes, which are zeros.
        pub fn room(w: *W, n: usize, alignment: usize) Error!usize {
            const at = std.mem.alignForward(usize, w.bytes.items.len, alignment);
            try w.bytes.appendNTimes(w.a, 0, at + n - w.bytes.items.len);
            return at;
        }

        /// Valid until something is added.
        pub fn view(w: *W, comptime T: type, at: usize) *T {
            return @ptrCast(@alignCast(w.bytes.items[at..][0..@sizeOf(T)]));
        }

        pub fn point(w: *W, at: usize, to: usize) void {
            w.view(usize, at).* = address(to);
        }

        pub fn allocator(w: *W, at: usize) Error!void {
            w.view([@sizeOf(A)]u8, at).* = @splat(0);
            try w.allocators.append(w.a, at);
        }

        /// Copies `items` once and returns where they are.
        pub fn place(w: *W, comptime T: type, items: []const T) Error!usize {
            const n = items.len * @sizeOf(T);
            // Short plain values are not worth a row in the table.
            const shared = comptime !plain(T);
            const slot: ?*usize = if (shared or n >= 64) blk: {
                const slot = try w.seen.getOrPut(w.a, .{ .address = @intFromPtr(items.ptr), .len = items.len, .type = identity(T) });
                if (slot.found_existing) return slot.value_ptr.*;
                break :blk slot.value_ptr;
            } else null;
            const at = std.mem.alignForward(usize, w.bytes.items.len, @alignOf(T));
            if (slot) |s| s.* = at;
            const have = w.bytes.items.len;
            try w.bytes.ensureUnusedCapacity(w.a, at - have + n);
            w.bytes.appendNTimesAssumeCapacity(0, at - have);
            w.bytes.appendSliceAssumeCapacity(@as([*]const u8, @ptrCast(items.ptr))[0..n]);
            if (comptime container(T, "pointed")) for (items, 0..) |*x, i| inline for (T.pointed) |name| {
                const F = @FieldType(T, name);
                const inner = try w.seen.getOrPut(w.a, .{ .address = @intFromPtr(&@field(x, name)), .len = 1, .type = identity(F) });
                if (inner.found_existing) return error.ImageOrder;
                inner.value_ptr.* = at + i * @sizeOf(T) + @offsetOf(T, name);
            };
            try w.later(T, at, items.len);
            return at;
        }

        /// The copies of `count` values from `at` on still hold pointers to the originals.
        pub fn later(w: *W, comptime T: type, at: usize, count: usize) Error!void {
            if (comptime plain(T)) return;
            if (count == 0) return;
            const Fix = struct {
                fn run(self: *W, here: usize) Error!void {
                    return self.fix(T, here);
                }
            };
            try w.tasks.append(w.a, .{ .fix = Fix.run, .at = at, .count = count, .stride = @sizeOf(T) });
        }

        fn fix(w: *W, comptime T: type, at: usize) Error!void {
            if (comptime plain(T)) return;
            if (T == A) return w.allocator(at);
            if (T == std.heap.ArenaAllocator) {
                w.view([@sizeOf(T)]u8, at).* = @splat(0);
                w.view(T, at).* = .init(undefined);
                return w.allocator(at + @offsetOf(T, "child_allocator"));
            }
            if (comptime container(T, "imaged")) {
                // Its fields can be other memory's by now, but not the copy of its own.
                const copy = w.view(T, at).*;
                return copy.imaged(w, at);
            }
            if (comptime container(T, "KV") and @hasField(T, "metadata")) return w.map(T, at);
            if (comptime container(T, "Slice") and @hasField(T, "bytes")) return w.columns(T, at);
            if (comptime container(T, "Slice") and @hasField(T, "items") and @hasField(T, "capacity")) {
                const items = w.view(T, at).items;
                try w.slice(@TypeOf(items), at + @offsetOf(T, "items"));
                w.view(T, at).capacity = items.len;
                return;
            }
            switch (@typeInfo(T)) {
                .pointer => |p| switch (p.size) {
                    .slice => return w.slice(T, at),
                    .one => {
                        const to = w.view(T, at).*;
                        w.point(at, try w.place(p.child, @as([*]const p.child, @ptrCast(to))[0..1]));
                    },
                    else => @compileError("an image cannot follow " ++ @typeName(T)),
                },
                .optional => {
                    const held = w.view(T, at);
                    if (held.*) |*x| try w.fix(@TypeOf(x.*), at + (@intFromPtr(x) - @intFromPtr(held)));
                },
                .array => |x| for (0..x.len) |i| try w.fix(x.child, at + i * @sizeOf(x.child)),
                .@"struct" => |s| inline for (s.field_names, s.field_types, s.field_attrs) |name, F, attrs| {
                    if (comptime attrs.@"comptime") continue;
                    if (comptime unsaved(T, name)) {
                        w.view([@sizeOf(F)]u8, at + @offsetOf(T, name)).* = @splat(0);
                        if (comptime attrs.defaultValue(F)) |x| {
                            if (comptime !alone(x)) @compileError("the default of " ++ @typeName(T) ++ "." ++ name ++ " points to something");
                            w.view(F, at + @offsetOf(T, name)).* = x;
                        }
                    } else {
                        if (comptime blind(F)) @compileError("an image cannot follow " ++ @typeName(T) ++ "." ++ name);
                        try w.fix(F, at + @offsetOf(T, name));
                    }
                },
                .@"union" => |u| {
                    if (u.tag_type == null) @compileError("an image cannot tell what " ++ @typeName(T) ++ " holds");
                    const held = w.view(T, at);
                    switch (held.*) {
                        inline else => |*x| if (comptime !plain(@TypeOf(x.*))) try w.fix(@TypeOf(x.*), at + (@intFromPtr(x) - @intFromPtr(held))),
                    }
                },
                else => @compileError("an image cannot hold " ++ @typeName(T)),
            }
        }

        fn slice(w: *W, comptime S: type, at: usize) Error!void {
            const p = @typeInfo(S).pointer;
            const items = w.view(S, at).*;
            // Its address means nothing, and may be undefined.
            const to = if (items.len == 0 and comptime p.sentinel() == null) {
                w.view(S, at).* = @constCast(@as([]const p.child, &.{}));
                w.view(usize, at).* = address(page);
                return;
            } else try w.place(p.child, items.ptr[0 .. items.len + @intFromBool(p.sentinel() != null)]);
            w.point(at, to);
        }

        fn map(w: *W, comptime T: type, at: usize) Error!void {
            const K = @FieldType(T.KV, "key");
            const V = @FieldType(T.KV, "value");
            if (@typeInfo(K) == .pointer and @typeInfo(K).pointer.size == .one) @compileError("the addresses that " ++ @typeName(T) ++ " hashes change");
            const old = w.view(T, at).*;
            if (old.count() == 0) {
                w.view(T, at).* = .empty;
                return;
            }
            const from = old.metadata.?;
            // The head that `std.hash_map` puts before its metadata.
            const Head = struct { values: [*]V, keys: [*]K, capacity: T.Size };
            comptime std.debug.assert(@sizeOf(std.meta.Child(@TypeOf(from))) == 1);
            const head = (@as([*]const Head, @ptrCast(@alignCast(from))) - 1)[0];
            const n = head.capacity;
            std.debug.assert(n == old.capacity());
            const start = try w.room(@sizeOf(Head) + n, @alignOf(Head));
            const metadata = start + @sizeOf(Head);
            @memcpy(w.bytes.items[metadata..][0..n], @as([*]const u8, @ptrCast(from))[0..n]);
            const keys = try w.column(K, head.keys[0..n], from);
            const values = try w.column(V, head.values[0..n], from);
            w.view(Head, start).capacity = n;
            w.point(start + @offsetOf(Head, "keys"), keys);
            w.point(start + @offsetOf(Head, "values"), values);
            w.point(at + @offsetOf(T, "metadata"), metadata);
        }

        /// The used ones among `items`. The others are undefined and become zeros.
        fn column(w: *W, comptime T: type, items: []const T, used: anytype) Error!usize {
            const at = try w.room(items.len * @sizeOf(T), @alignOf(T));
            if (@sizeOf(T) == 0) return at;
            for (items, used, 0..) |*x, meta, i| if (meta.isUsed()) {
                const here = at + i * @sizeOf(T);
                w.view(T, here).* = x.*;
                try w.later(T, here, 1);
            };
            return at;
        }

        fn columns(w: *W, comptime T: type, at: usize) Error!void {
            const from = w.view(T, at).slice();
            const n = from.len;
            if (n == 0) {
                w.view(T, at).* = .empty;
                return;
            }
            const start = try w.room(T.capacityInBytes(n), 16);
            // Where the columns of a list without spare room lie.
            const layout: T = .{ .bytes = @ptrFromInt(page), .len = n, .capacity = n };
            inline for (comptime std.enums.values(T.Field)) |field| {
                const old = from.items(field);
                const F = @TypeOf(old[0]);
                if (@sizeOf(F) == 0) continue;
                const here = start + (@intFromPtr(layout.slice().items(field).ptr) - page);
                @memcpy(w.bytes.items[here..][0 .. n * @sizeOf(F)], std.mem.sliceAsBytes(old));
                try w.later(F, here, n);
            }
            w.view(T, at).* = layout;
            w.point(at + @offsetOf(T, "bytes"), start);
        }

        /// Everything that `root` reaches, as the bytes of a file. Nothing may change it meanwhile.
        pub fn image(a: A, above: Above, key: Key, comptime T: type, root: *const T, expected: usize) Error![]align(page) const u8 {
            var w: W = .{ .a = a, .above = above };
            try w.bytes.ensureTotalCapacityPrecise(a, expected);
            // Empty slices point to the page after the header, which so exists.
            _ = try w.room(page, page);
            const at = try w.place(T, root[0..1]);
            while (w.tasks.pop()) |task| for (0..task.count) |i| try task.fix(&w, task.at + i * task.stride);
            const list = try w.room(w.allocators.items.len * 8, 8);
            @memcpy(w.bytes.items[list..], dense.bytes(w.allocators.items));
            // Whole pages, so that reading past the last object cannot leave the file.
            _ = try w.room(0, page);
            w.view(Header, 0).* = .{ .key = key, .len = w.bytes.items.len, .root = at, .allocators = list, .allocators_len = w.allocators.items.len };
            w.view(Header, 0).sum = sum(w.bytes.items);
            return w.bytes.items;
        }
    };
}

fn sum(bytes: []const u8) u64 {
    // Not XxHash3: the standard library's takes twenty times as long, which was half the cost of writing an image.
    return std.hash.Wyhash.hash(0, bytes[@sizeOf(u64)..]);
}

/// Adding up the whole file takes longer than a small build. So the file `NAME.seal` holds the sum of the image that was
/// found right, with the size, the inode and the times of its file. No program can change a file and keep its `ctime`.
const Seal = extern struct {
    sum: u64,
    size: u64,
    inode: u64,
    mtime: i64,
    ctime: i64,

    fn of(io: Io, file: Io.File, right: u64) !Seal {
        const stat = try file.stat(io);
        return .{ .sum = right, .size = stat.size, .inode = @intCast(stat.inode), .mtime = @truncate(stat.mtime.nanoseconds), .ctime = @truncate(stat.ctime.nanoseconds) };
    }
};

const SealName = struct { bytes: [256]u8 = undefined };
fn sealName(buf: *SealName, name: []const u8) ![]const u8 {
    return std.fmt.bufPrint(&buf.bytes, "{s}.seal", .{name}) catch error.NameTooLong;
}

fn seal(io: Io, dir: Io.Dir, name: []const u8, file: Io.File, right: u64) !void {
    var buf: SealName = .{};
    const it: Seal = try .of(io, file, right);
    try publication.write(io, dir, try sealName(&buf, name), &.{dense.one(&it)}, .{ .kind = .private });
}

fn sealed(io: Io, dir: Io.Dir, name: []const u8, file: Io.File, right: u64) !bool {
    var buf: SealName = .{};
    var bytes: [@sizeOf(Seal) + 1]u8 = undefined;
    const found = dir.readFile(io, try sealName(&buf, name), &bytes) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    const it: Seal = try .of(io, file, right);
    return std.mem.eql(u8, found, dense.one(&it));
}

fn container(comptime T: type, comptime name: []const u8) bool {
    return switch (@typeInfo(T)) {
        .@"struct", .@"union", .@"enum", .@"opaque" => @hasDecl(T, name),
        else => false,
    };
}

fn unsaved(comptime T: type, comptime name: []const u8) bool {
    if (!container(T, "unsaved")) return false;
    for (T.unsaved) |x| if (std.mem.eql(u8, x, name)) return true;
    return false;
}

/// Whether a value points to nothing.
fn alone(comptime x: anytype) bool {
    return switch (@typeInfo(@TypeOf(x))) {
        .pointer => |p| p.size == .slice and x.len == 0,
        .optional => if (x) |y| alone(y) else true,
        .@"struct" => |s| {
            for (s.field_names) |name| if (!alone(@field(x, name))) return false;
            return true;
        },
        .@"union" => switch (x) {
            inline else => |y| alone(y),
        },
        else => plain(@TypeOf(x)),
    };
}

fn blind(comptime T: type) bool {
    return switch (@typeInfo(T)) {
        .optional => |o| blind(o.child),
        .pointer => |p| switch (p.size) {
            .slice => false,
            .one => @typeInfo(p.child) == .@"fn" or @typeInfo(p.child) == .@"opaque",
            .many, .c => true,
        },
        else => false,
    };
}

/// Whether the bytes of a value say everything.
fn plain(comptime T: type) bool {
    @setEvalBranchQuota(100_000);
    if (container(T, "imaged") or container(T, "unsaved")) return false;
    return switch (@typeInfo(T)) {
        .pointer, .@"fn", .@"opaque" => false,
        .optional => |o| plain(o.child),
        .array => |x| plain(x.child),
        .@"struct" => |s| {
            for (s.field_types, s.field_attrs) |F, attrs| if (!attrs.@"comptime" and !plain(F)) return false;
            return true;
        },
        .@"union" => |u| {
            for (u.field_types) |F| if (!plain(F)) return false;
            return true;
        },
        else => true,
    };
}

pub fn Image(comptime T: type) type {
    return struct {
        memory: []align(std.heap.page_size_min) u8,
        root: *T,

        /// Null when there is none. An error names what is wrong with the one there is.
        /// `a` stands where the saved values held an allocator.
        pub fn open(io: Io, dir: Io.Dir, name: []const u8, key: Key, a: A) !?@This() {
            if (builtin.os.tag == .windows) return error.GapImageMapping;
            const file = dir.openFile(io, name, .{}) catch |err| switch (err) {
                error.FileNotFound => return null,
                else => return err,
            };
            defer file.close(io);
            const size = std.math.cast(usize, try file.length(io)) orelse return error.TornImage;
            if (size < page or size % page != 0) return error.TornImage;
            // A hint: the system never replaces a mapping that is there.
            const memory = try std.posix.mmap(@ptrFromInt(base), size, .{ .READ = true, .WRITE = true }, .{ .TYPE = .PRIVATE }, file.handle, 0);
            errdefer std.posix.munmap(memory);
            const head: *const Header = @ptrCast(memory.ptr);
            if (head.magic != magic or head.len != size) return error.TornImage;
            if (!std.mem.eql(u8, &head.key, &key)) return error.OtherImage;
            if (@intFromPtr(memory.ptr) != base) return error.ImageAddressTaken;
            if (!try sealed(io, dir, name, file, head.sum)) {
                if (head.sum != sum(memory)) return error.TornImage;
                try seal(io, dir, name, file, head.sum);
            }
            const sites = @as([*]const u64, @ptrCast(@alignCast(memory.ptr + head.allocators)))[0..head.allocators_len];
            for (sites) |at| @as(*A, @ptrCast(@alignCast(memory.ptr + at))).* = a;
            return .{ .memory = memory, .root = @ptrCast(@alignCast(memory.ptr + head.root)) };
        }

        pub fn close(self: @This()) void {
            std.posix.munmap(self.memory);
        }

        /// A reader sees the old file or the whole new one, whatever ends this process. Returns the size.
        pub fn save(above: anytype, a: A, io: Io, dir: Io.Dir, name: []const u8, key: Key, root: *const T, expected: usize) !usize {
            var arena = std.heap.ArenaAllocator.init(a);
            defer arena.deinit();
            const bytes = try Writer(@TypeOf(above)).image(arena.allocator(), above, key, T, root, expected);
            // A power cut cannot leave the name without the bytes, so the seal below stays true.
            try publication.write(io, dir, name, &.{bytes}, .{ .kind = .private, .sync = .file });
            const file = try dir.openFile(io, name, .{});
            defer file.close(io);
            // Another build may have replaced it since. That image is checked by whoever opens it.
            var head: Header = undefined;
            const own = @as(*const Header, @ptrCast(bytes.ptr)).sum;
            if (try file.readPositionalAll(io, std.mem.asBytes(&head), 0) == @sizeOf(Header) and head.sum == own) try seal(io, dir, name, file, own);
            return bytes.len;
        }
    };
}

test "store.heap_image a mapped copy equals the original and can grow" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const Node = struct { next: ?*@This() = null, name: []const u8, by: std.AutoHashMapUnmanaged(u32, []const u8) = .empty };
    const Value = union(enum) { none, node: *Node, list: []const []const u8, pair: struct { u32, ?[:0]const u8 } };
    const Row = struct { id: u8, value: Value };
    const Root = struct {
        pub const unsaved = .{"read"};
        pub const pointed = .{"open"};
        a: A,
        inner: ?*std.ArrayList(u64) = null,
        read: *const fn () void,
        rows: std.MultiArrayList(Row) = .empty,
        same: []const Value,
        open: std.ArrayList(u64) = .empty,
        nothing: []const Node = &.{},
        fn call() void {}
    };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var x: Node = .{ .name = "x" };
    var y: Node = .{ .name = "y", .next = &x };
    x.next = &y;
    for (0..100) |i| try x.by.put(a, @intCast(i), try std.fmt.allocPrint(a, "{d}", .{i}));
    const values = [_]Value{ .none, .{ .node = &x }, .{ .list = &.{ "a", "", "bc" } }, .{ .pair = .{ 7, "z" } } };
    var root: Root = .{ .a = a, .read = Root.call, .same = &values };
    for (values, 0..) |v, i| try root.rows.append(a, .{ .id = @intCast(i), .value = v });
    try root.open.append(a, 5);
    root.inner = &root.open;

    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const It = Image(Root);
    const key: Key = @splat(1);
    try t.expectEqual(null, try It.open(t.io, tmp.dir, "i", key, a));
    const size = try It.save({}, t.allocator, t.io, tmp.dir, "i", key, &root, 0);
    // The second generation is a copy of the mapped first one.
    for (0..2) |_| {
        const image = (try It.open(t.io, tmp.dir, "i", key, a)).?;
        defer image.close();
        const r = image.root;
        for (0..100) |i| if (r.same[1].node.by.get(@intCast(i))) |s| try t.expectEqual(i, try std.fmt.parseInt(usize, s, 10)) else return error.Missing;
        try t.expectEqual(r.same[1].node, r.rows.get(1).value.node);
        try t.expectEqual(r.same[1].node, r.same[1].node.next.?.next.?);
        try t.expectEqualStrings("bc", r.rows.get(2).value.list[2]);
        try t.expectEqual(0, r.rows.get(2).value.list[1].len);
        try t.expectEqualStrings("z", r.same[3].pair[1].?);
        try t.expectEqual(0, r.nothing.len);
        try r.open.append(r.a, 6);
        try r.rows.append(r.a, .{ .id = 9, .value = .none });
        try r.same[1].node.by.put(r.a, 100, "100");
        try t.expectEqual(5, r.open.items[0]);
        try t.expectEqual(&r.open, r.inner.?);
        // One at a time: every image has the same address.
        try t.expectError(error.ImageAddressTaken, It.open(t.io, tmp.dir, "i", key, a));
        _ = try It.save({}, t.allocator, t.io, tmp.dir, "i", key, r, 0);
    }
    const image = (try It.open(t.io, tmp.dir, "i", key, a)).?;
    try t.expectEqual(3, image.root.open.items.len);
    try t.expectEqual(6, image.root.rows.len);
    image.close();
    try t.expectError(error.OtherImage, It.open(t.io, tmp.dir, "i", @splat(2), a));
    // Without the seal, or with a wrong one, the image itself is checked.
    for ([_]?[]const u8{ null, "", &@as([41]u8, @splat('x')) }) |bad| {
        if (bad) |data| try tmp.dir.writeFile(t.io, .{ .sub_path = "i.seal", .data = data }) else try tmp.dir.deleteFile(t.io, "i.seal");
        (try It.open(t.io, tmp.dir, "i", key, a)).?.close();
        try t.expectEqual(@sizeOf(Seal), (try tmp.dir.statFile(t.io, "i.seal", .{})).size);
    }
    // What a disk or another program can do to it.
    const whole = try tmp.dir.readFileAlloc(t.io, "i", a, .unlimited);
    try t.expect(whole.len >= size);
    for ([_]usize{ 0, 1, page, whole.len - page, whole.len - 1 }) |n| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "i", .data = whole[0..n] });
        try t.expectError(error.TornImage, It.open(t.io, tmp.dir, "i", key, a));
    }
    for ([_]usize{ 9, @sizeOf(Header) - 1, @sizeOf(Header) + 1, page + 8, whole.len - 1 }) |i| {
        whole[i] ^= 1;
        try tmp.dir.writeFile(t.io, .{ .sub_path = "i", .data = whole });
        try t.expectError(error.TornImage, It.open(t.io, tmp.dir, "i", key, a));
        whole[i] ^= 1;
    }
}

/// The system as a process sees it that ends at its write or rename number `left`: a write is torn, and nothing after it
/// happens, not even the removal of a temporary file.
const Ending = struct {
    var left: usize = 0;
    var under: Io = undefined;
    var table: Io.VTable = undefined;

    fn io(real: Io, steps: usize) Io {
        left = steps;
        under = real;
        table = real.vtable.*;
        table.operate = operate;
        table.dirCreateFileAtomic = create;
        table.dirRename = rename;
        table.dirDeleteFile = delete;
        return .{ .userdata = real.userdata, .vtable = &table };
    }

    fn over() bool {
        if (left == 0) return true;
        left -= 1;
        return false;
    }

    fn operate(data: ?*anyopaque, it: Io.Operation) Io.Cancelable!Io.Operation.Result {
        if (it != .file_write_streaming) return under.vtable.operate(data, it);
        if (left == 0) return .{ .file_write_streaming = error.NoSpaceLeft };
        left -= 1;
        if (left != 0) return under.vtable.operate(data, it);
        const first = for (it.file_write_streaming.data) |part| {
            if (part.len != 0) break part;
        } else it.file_write_streaming.header;
        const torn = try under.vtable.operate(data, .{ .file_write_streaming = .{ .file = it.file_write_streaming.file, .data = &.{first[0 .. first.len / 2]} } });
        return .{ .file_write_streaming = if (torn.file_write_streaming) |_| error.NoSpaceLeft else |err| err };
    }

    fn create(data: ?*anyopaque, dir: Io.Dir, path: []const u8, o: Io.Dir.CreateFileAtomicOptions) Io.Dir.CreateFileAtomicError!Io.File.Atomic {
        return if (over()) error.NoSpaceLeft else under.vtable.dirCreateFileAtomic(data, dir, path, o);
    }

    fn rename(data: ?*anyopaque, from: Io.Dir, old: []const u8, to: Io.Dir, new: []const u8) Io.Dir.RenameError!void {
        return if (over()) error.NoSpaceLeft else under.vtable.dirRename(data, from, old, to, new);
    }

    fn delete(data: ?*anyopaque, dir: Io.Dir, path: []const u8) Io.Dir.DeleteFileError!void {
        return if (over()) error.Unexpected else under.vtable.dirDeleteFile(data, dir, path);
    }
};

test "store.heap_image a process that ends while it writes leaves the old image or the new one" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const Root = struct { n: u64, part: []const u32 };
    const It = Image(Root);
    const key: Key = @splat(1);
    const words: [100]u32 = @splat(3);
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]bool{ false, true }) |replaces| {
        // The new image is found once it has its name, which happens at one step.
        var found = false;
        for (0..100) |steps| {
            var tmp = t.tmpDir(.{});
            defer tmp.cleanup();
            const old: Root = .{ .n = 1, .part = &words };
            if (replaces) _ = try It.save({}, t.allocator, t.io, tmp.dir, "i", key, &old, 0);
            var ended = false;
            {
                const root: Root = .{ .n = 2, .part = &words };
                _ = It.save({}, t.allocator, Ending.io(t.io, steps), tmp.dir, "i", key, &root, 0) catch |err| {
                    try t.expectEqual(error.NoSpaceLeft, err);
                    ended = true;
                };
            }
            const image = try It.open(t.io, tmp.dir, "i", key, a);
            if (image) |x| {
                defer x.close();
                try t.expect(x.root.n == 2 or (replaces and x.root.n == 1));
                try t.expect(!found or x.root.n == 2);
                found = x.root.n == 2;
                try t.expectEqualSlices(u32, &words, x.root.part);
            } else try t.expect(!replaces and !found);
            // The next build is not in the way of what is left.
            const next: Root = .{ .n = 3, .part = &words };
            _ = try It.save({}, t.allocator, t.io, tmp.dir, "i", key, &next, 0);
            const last = (try It.open(t.io, tmp.dir, "i", key, a)).?;
            defer last.close();
            try t.expectEqual(3, last.root.n);
            if (!ended) {
                // Two files, each created, written and renamed.
                try t.expect(found and steps >= 6);
                break;
            }
        } else return error.NeverEnds;
    }
}
