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
//! What few programs read is `Asleep` (`asleep.zig`): packed in a second part of the file, and unpacked by its first
//! reader. A later image takes these packs over as they are.
//!
//! The layout is the compiler's own, so the key must hold the compiler's digest.
const std = @import("std");
const builtin = @import("builtin");
const publication = @import("publication.zig");
const asleep = @import("asleep.zig");
const Io = std.Io;
const A = std.mem.Allocator;

pub const Key = [32]u8;
/// Far from where a system puts programs, stacks and heaps.
const base: usize = 0x2000_0000_0000;
const magic: u64 = 0x31676d49_7a616c42;
const page = std.heap.page_size_max;

const Header = extern struct {
    /// Of what follows in the first part of the file.
    sum: u64 = 0,
    magic: u64 = magic,
    key: Key,
    /// Of both parts of the file. Each is whole pages.
    len: u64,
    packs_len: u64 = 0,
    packs_sum: u64 = 0,
    /// The bytes among `packs_len` that mean something.
    packs_used: u64 = 0,
    /// How much address space the packs unpack to.
    rooms: u64 = 0,
    root: u64 = 0,
    /// Offsets of the allocators.
    allocators: u64 = 0,
    allocators_len: u64 = 0,
};

/// `Above` holds what the values' own files cannot name. `imaged` finds it in `w.above`.
pub fn Writer(comptime Above: type) type {
    return struct {
        const W = @This();
        pub const Error = asleep.Error || error{
            /// A pointer to a `pointed` field was met before the value around it.
            ImageOrder,
            /// What sleeps is plain data.
            AllocatorAsleep,
            /// What can derive a field from the others has to sleep.
            DerivedAwake,
        };
        const Origin = struct { address: usize, len: usize, type: usize };
        const Task = struct { fix: *const fn (*W, usize) Error!void, at: usize, count: usize, stride: usize };

        a: A,
        above: Above,
        bytes: std.ArrayListAligned(u8, .fromByteUnits(page)) = .empty,
        seen: std.AutoHashMapUnmanaged(Origin, usize) = .empty,
        tasks: std.ArrayList(Task) = .empty,
        allocators: std.ArrayList(u64) = .empty,
        naps: std.ArrayList(Asleep) = .empty,
        /// Set while a part that sleeps is copied. Its pointers are offsets then.
        part: ?*Part = null,

        /// The pointer at `at` leads to `from`, and `nap` is the part's.
        const Asleep = struct { copy: *const fn (*W, *const anyopaque, usize) Error!void, from: *const anyopaque, len: usize, at: usize, nap: usize };
        const Part = struct { runs: std.ArrayList(asleep.Run) = .empty, links: std.ArrayList(u32) = .empty };

        fn identity(comptime T: type) usize {
            const Unique = struct {
                const Of = T;
                var byte: u8 = 0;
            };
            return @intFromPtr(&Unique.byte);
        }

        /// Tells how the next bytes of a part that sleeps are packed.
        fn run(w: *W, at: usize, n: usize, stride: usize) Error!void {
            const p = w.part orelse return;
            if (n == 0) return;
            if (at + n * @max(1, stride) > std.math.maxInt(u32)) return error.ImageTooLarge;
            try p.runs.append(w.a, .{ .at = @intCast(at), .n = @intCast(n), .stride = @intCast(stride) });
        }

        /// Room for `n` bytes, which are zeros.
        pub fn room(w: *W, n: usize, alignment: usize) Error!usize {
            const at = try w.extend(n, alignment);
            try w.run(at, n, 1);
            return at;
        }

        fn extend(w: *W, n: usize, alignment: usize) Error!usize {
            const at = std.mem.alignForward(usize, w.bytes.items.len, alignment);
            try w.bytes.appendNTimes(w.a, 0, at + n - w.bytes.items.len);
            return at;
        }

        /// Valid until something is added.
        pub fn view(w: *W, comptime T: type, at: usize) *T {
            return @ptrCast(@alignCast(w.bytes.items[at..][0..@sizeOf(T)]));
        }

        pub fn point(w: *W, at: usize, to: usize) Error!void {
            w.view(usize, at).* = if (w.part == null) base + to else to;
            if (w.part) |p| try p.links.append(w.a, std.math.cast(u32, at) orelse return error.ImageTooLarge);
        }

        pub fn allocator(w: *W, at: usize) Error!void {
            if (w.part != null) return error.AllocatorAsleep;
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
            try w.run(at, items.len, @sizeOf(T));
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
            if (comptime container(T, "Held") and @hasField(T, "nap")) {
                const it = w.view(T, at).*;
                const p = @typeInfo(T.Held).pointer;
                const items: []const p.child = if (p.size == .slice) it.value else @as([*]const p.child, @ptrCast(it.value))[0..1];
                return w.sleep(p.child, items, at + @offsetOf(T, "value"), it.nap, at + @offsetOf(T, "nap"));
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
                        try w.point(at, try w.place(p.child, @as([*]const p.child, @ptrCast(to))[0..1]));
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
                    if (comptime listed(T, "derived", name)) {
                        if (w.part == null) return error.DerivedAwake;
                        const items = w.view(F, at + @offsetOf(T, name)).*;
                        const E = @typeInfo(F).pointer.child;
                        const to = try w.extend(items.len * @sizeOf(E), @alignOf(E));
                        try w.run(to, items.len * @sizeOf(E), 0);
                        try w.point(at + @offsetOf(T, name), to);
                    } else if (comptime listed(T, "unsaved", name)) {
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
                return w.point(at, if (w.part == null) page else 0);
            } else try w.place(p.child, items.ptr[0 .. items.len + @intFromBool(p.sentinel() != null)]);
            try w.point(at, to);
        }

        /// Packs what the pointer at `at` leads to, or keeps the pack that it has.
        pub fn sleep(w: *W, comptime T: type, items: []const T, at: usize, nap: asleep.Nap, nap_at: usize) Error!void {
            if (nap.pack != 0) {
                w.view(asleep.Nap, nap_at).* = .of(nap.pack - 1);
                w.view(usize, at).* = @intFromPtr(items.ptr);
                return;
            }
            w.view(asleep.Nap, nap_at).* = .{};
            if (items.len == 0) return w.point(at, page);
            const Copy = struct {
                fn copy(self: *W, from: *const anyopaque, len: usize) Error!void {
                    _ = try self.place(T, @as([*]const T, @ptrCast(@alignCast(from)))[0..len]);
                }
            };
            try w.naps.append(w.a, .{ .copy = Copy.copy, .from = @ptrCast(items.ptr), .len = items.len, .at = at, .nap = nap_at });
        }

        /// Packs some parts. Every thread has a draft of its own.
        fn doze(above: Above, naps: []const Asleep, d: *asleep.Draft) Error!void {
            var part: Part = .{};
            var w: W = .{ .a = d.a, .above = above, .part = &part };
            for (naps) |nap| {
                w.bytes.clearRetainingCapacity();
                w.seen.clearRetainingCapacity();
                part.runs.clearRetainingCapacity();
                part.links.clearRetainingCapacity();
                try nap.copy(&w, nap.from, nap.len);
                try w.finish();
                // The columns of a list are not in the order of its fields.
                std.sort.insertion(asleep.Run, part.runs.items, {}, struct {
                    fn before(_: void, x: asleep.Run, y: asleep.Run) bool {
                        return x.at < y.at;
                    }
                }.before);
                try d.add(w.bytes.items, part.runs.items, part.links.items);
            }
        }

        fn finish(w: *W) Error!void {
            while (w.tasks.pop()) |task| for (0..task.count) |i| try task.fix(w, task.at + i * task.stride);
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
            try w.point(start + @offsetOf(Head, "keys"), keys);
            try w.point(start + @offsetOf(Head, "values"), values);
            try w.point(at + @offsetOf(T, "metadata"), metadata);
        }

        /// The used ones among `items`. The others are undefined and become zeros.
        fn column(w: *W, comptime T: type, items: []const T, used: anytype) Error!usize {
            const at = try w.extend(items.len * @sizeOf(T), @alignOf(T));
            if (@sizeOf(T) == 0) return at;
            try w.run(at, items.len, @sizeOf(T));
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
            const start = try w.extend(T.capacityInBytes(n), 16);
            // Where the columns of a list without spare room lie.
            const layout: T = .{ .bytes = @ptrFromInt(page), .len = n, .capacity = n };
            inline for (comptime std.enums.values(T.Field)) |field| {
                const old = from.items(field);
                const F = @TypeOf(old[0]);
                if (@sizeOf(F) == 0) continue;
                const here = start + (@intFromPtr(layout.slice().items(field).ptr) - page);
                @memcpy(w.bytes.items[here..][0 .. n * @sizeOf(F)], std.mem.sliceAsBytes(old));
                try w.run(here, n, @sizeOf(F));
                try w.later(F, here, n);
            }
            w.view(T, at).* = layout;
            try w.point(at + @offsetOf(T, "bytes"), start);
        }

        /// The parts of a file. All are whole pages together.
        const File = struct { hot: []align(page) const u8, packs: [2][]const u8 };

        /// Everything that `root` reaches. Nothing may change it meanwhile. `old` is the open image, if there is one.
        pub fn image(a: A, above: Above, key: Key, comptime T: type, root: *const T, old: ?*const Header) Error!File {
            var w: W = .{ .a = a, .above = above };
            // Memory that nothing touches costs nothing, and growing copies.
            try w.bytes.ensureTotalCapacityPrecise(a, if (old) |x| x.len else if (builtin.is_test) page else 1 << 28);
            // Empty slices point to the page after the header, which so exists.
            _ = try w.room(page, page);
            const at = try w.place(T, root[0..1]);
            try w.finish();
            const list = try w.room(w.allocators.items.len * 8, 8);
            @memcpy(w.bytes.items[list..], std.mem.sliceAsBytes(w.allocators.items));
            // Whole pages, so that reading past the last object cannot leave the file.
            _ = try w.room(0, page);

            var draft: asleep.Draft = .{ .a = a };
            try doze(above, w.naps.items, &draft);
            const before: []const u8 = if (old) |x| @as([*]const u8, @ptrFromInt(asleep.packs))[0..x.packs_used] else &.{};
            var packer: asleep.Packer = .{ .a = a, .start = std.math.cast(u32, before.len) orelse return error.ImageTooLarge };
            var rooms: usize = if (old) |x| x.rooms else 0;
            var cursor: asleep.Packer.Cursor = .{};
            for (w.naps.items) |nap| {
                const part = (try packer.next(&draft, &cursor)).?;
                w.view(usize, nap.at).* = asleep.rooms + rooms;
                w.view(asleep.Nap, nap.nap).* = .of(part.at);
                rooms = std.mem.alignForward(usize, rooms + part.size, asleep.alignment);
            }
            const used = before.len + packer.bytes.items.len;
            // The reader of a pack may load a few bytes after it.
            const packed_len = std.mem.alignForward(usize, used + 16, page);
            try packer.bytes.appendNTimes(a, 0, packed_len - used);

            var h = std.hash.XxHash3.init(0);
            for ([_][]const u8{ before, packer.bytes.items }) |x| h.update(x);
            w.view(Header, 0).* = .{
                .key = key,
                .len = w.bytes.items.len + packed_len,
                .packs_len = packed_len,
                .packs_sum = h.final(),
                .packs_used = used,
                .rooms = rooms,
                .root = at,
                .allocators = list,
                .allocators_len = w.allocators.items.len,
            };
            w.view(Header, 0).sum = sum(w.bytes.items);
            return .{ .hot = w.bytes.items, .packs = .{ before, packer.bytes.items } };
        }
    };
}

fn sum(bytes: []const u8) u64 {
    return std.hash.XxHash3.hash(0, bytes[@sizeOf(u64)..]);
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
    try publication.write(io, dir, try sealName(&buf, name), &.{std.mem.asBytes(&it)}, .{ .kind = .private });
}

fn sealed(io: Io, dir: Io.Dir, name: []const u8, file: Io.File, right: u64) !bool {
    var buf: SealName = .{};
    var bytes: [@sizeOf(Seal) + 1]u8 = undefined;
    const found = dir.readFile(io, try sealName(&buf, name), &bytes) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    const it: Seal = try .of(io, file, right);
    return std.mem.eql(u8, found, std.mem.asBytes(&it));
}

fn container(comptime T: type, comptime name: []const u8) bool {
    return switch (@typeInfo(T)) {
        .@"struct", .@"union", .@"enum", .@"opaque" => @hasDecl(T, name),
        else => false,
    };
}

fn listed(comptime T: type, comptime list: []const u8, comptime name: []const u8) bool {
    if (!container(T, list)) return false;
    for (@field(T, list)) |x| if (std.mem.eql(u8, x, name)) return true;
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
        /// What the file holds in place, its packs, and the room for what is unpacked.
        maps: [3][]align(std.heap.page_size_min) u8,
        root: *T,

        pub fn header(self: @This()) *const Header {
            return @ptrCast(self.maps[0].ptr);
        }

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
            var h: Header = undefined;
            if (size < page or size % page != 0 or try file.readPositionalAll(io, std.mem.asBytes(&h), 0) != @sizeOf(Header)) return error.TornImage;
            if (h.magic != magic or h.len != size or h.packs_len >= size or h.packs_len % page != 0) return error.TornImage;
            if (!std.mem.eql(u8, &h.key, &key)) return error.OtherImage;
            const hot = size - @as(usize, @intCast(h.packs_len));
            var maps: [3][]align(std.heap.page_size_min) u8 = undefined;
            var n: usize = 0;
            errdefer for (maps[0..n]) |m| std.posix.munmap(m);
            for ([_]usize{ base, asleep.packs, asleep.rooms }, [_]u64{ hot, h.packs_len, @max(1, h.rooms) }, &maps, 0..) |want, len, *m, i| {
                const file_map: std.posix.MAP = .{ .TYPE = .PRIVATE };
                const empty: std.posix.MAP = .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .NORESERVE = true };
                // The address is a hint: the system never replaces a mapping that is there.
                m.* = try std.posix.mmap(@ptrFromInt(want), std.math.cast(usize, len) orelse return error.TornImage, .{ .READ = true, .WRITE = i != 1 }, if (i == 2) empty else file_map, if (i == 2) -1 else file.handle, if (i == 1) hot else 0);
                n += 1;
                if (@intFromPtr(m.ptr) != want) return error.ImageAddressTaken;
            }
            if (!try sealed(io, dir, name, file, h.sum)) {
                if (h.sum != sum(maps[0]) or h.packs_sum != std.hash.XxHash3.hash(0, maps[1])) return error.TornImage;
                try seal(io, dir, name, file, h.sum);
            }
            const memory = maps[0];
            const sites = @as([*]const u64, @ptrCast(@alignCast(memory.ptr + @as(usize, @intCast(h.allocators)))))[0..@intCast(h.allocators_len)];
            for (sites) |at| @as(*A, @ptrCast(@alignCast(memory.ptr + @as(usize, @intCast(at))))).* = a;
            return .{ .maps = maps, .root = @ptrCast(@alignCast(memory.ptr + @as(usize, @intCast(h.root)))) };
        }

        pub fn close(self: @This()) void {
            for (self.maps) |m| std.posix.munmap(m);
        }

        /// A reader sees the old file or the whole new one, whatever ends this process. `old` is the open image that
        /// parts of `root` lie in. Returns the size.
        pub fn save(above: anytype, a: A, io: Io, dir: Io.Dir, name: []const u8, key: Key, root: *const T, old: ?@This()) !usize {
            var arena = std.heap.ArenaAllocator.init(a);
            defer arena.deinit();
            const made = try Writer(@TypeOf(above)).image(arena.allocator(), above, key, T, root, if (old) |x| x.header() else null);
            const bytes = made.hot;
            // A power cut cannot leave the name without the bytes, so the seal below stays true.
            try publication.write(io, dir, name, &.{ bytes, made.packs[0], made.packs[1] }, .{ .kind = .private, .sync = .file });
            const file = try dir.openFile(io, name, .{});
            defer file.close(io);
            // Another build may have replaced it since. That image is checked by whoever opens it.
            var head: Header = undefined;
            const own = @as(*const Header, @ptrCast(bytes.ptr)).sum;
            if (try file.readPositionalAll(io, std.mem.asBytes(&head), 0) == @sizeOf(Header) and head.sum == own) try seal(io, dir, name, file, own);
            return bytes.len + made.packs[0].len + made.packs[1].len;
        }
    };
}

test "store.heap_image a mapped copy equals the original and can grow" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const Node = struct { next: ?*@This() = null, name: []const u8, by: std.AutoHashMapUnmanaged(u32, []const u8) = .empty };
    const Value = union(enum) { none, node: *Node, list: []const []const u8, pair: struct { u32, ?[:0]const u8 } };
    const Row = struct { id: u8, value: Value };
    const Leaf = struct {
        pub const derived = .{"twice"};
        names: []const []const u8,
        numbers: std.MultiArrayList(struct { a: u8, b: ?u32 }),
        ones: []const u32,
        twice: []const u32 = &.{},
        self: ?*const u64,
        pub fn derive(l: *@This()) void {
            for (@constCast(l.twice), l.ones) |*to, one| to.* = 2 * one;
        }
    };
    const Asleep = asleep.Asleep;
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
        cold: []const Asleep(*const Leaf) = &.{},
        words: Asleep([]const u16) = .{ .value = &.{} },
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
    var leaves: [3]Leaf = undefined;
    var cold: std.ArrayList(Asleep(*const Leaf)) = .empty;
    for (&leaves, 0..) |*l, i| {
        l.* = .{ .names = if (i == 0) &.{} else &.{ "one", "", "three" }, .numbers = .empty, .ones = try a.dupe(u32, &.{ 1, 2, @intCast(i) }), .twice = try a.dupe(u32, &.{ 2, 4, @intCast(2 * i) }), .self = if (i == 1) null else &77 };
        for (0..i * 40) |j| try l.numbers.append(a, .{ .a = @truncate(j), .b = if (j % 3 == 0) null else @intCast(j * j) });
        try cold.append(a, .{ .value = l });
    }
    root.cold = cold.items[0..2];
    root.words = .{ .value = &.{ 5, 6, 7 } };

    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const It = Image(Root);
    const key: Key = @splat(1);
    try t.expectEqual(null, try It.open(t.io, tmp.dir, "i", key, a));
    const size = try It.save({}, t.allocator, t.io, tmp.dir, "i", key, &root, null);
    // The second generation is a copy of the mapped first one.
    for (0..2) |round| {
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
        try t.expectEqual(2 + round, r.cold.len);
        // The second round reads a part that the first one left asleep, and one that it added.
        if (round == 1) try t.expectEqual(7, r.words.get()[2]);
        for (r.cold, 0..) |*part, i| if (round == 1 or i == 1) {
            const l = part.get();
            try t.expectEqual(i * 40, l.numbers.len);
            for (0..l.numbers.len) |j| try t.expectEqual(if (j % 3 == 0) null else @as(u32, @intCast(j * j)), l.numbers.get(j).b);
            try t.expectEqualSlices(u32, &.{ 2, 4, @intCast(2 * i) }, l.twice);
            if (i != 0) try t.expectEqualStrings("three", l.names[2]);
            try t.expectEqual(if (i == 1) null else @as(?u64, 77), if (l.self) |p| p.* else null);
        };
        if (round == 0) {
            r.cold = try std.mem.concat(r.a, Asleep(*const Leaf), &.{ r.cold, cold.items[2..] });
            r.nothing = &.{};
        }
        try r.open.append(r.a, 6);
        try r.rows.append(r.a, .{ .id = 9, .value = .none });
        try r.same[1].node.by.put(r.a, 100, "100");
        try t.expectEqual(5, r.open.items[0]);
        try t.expectEqual(&r.open, r.inner.?);
        // One at a time: every image has the same address.
        try t.expectError(error.ImageAddressTaken, It.open(t.io, tmp.dir, "i", key, a));
        _ = try It.save({}, t.allocator, t.io, tmp.dir, "i", key, r, image);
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
    for ([_]usize{ 9, @sizeOf(Header) - 1, @sizeOf(Header) + 1, page + 8, whole.len - page, whole.len - 1 }) |i| {
        whole[i] ^= 1;
        try tmp.dir.writeFile(t.io, .{ .sub_path = "i", .data = whole });
        try t.expectError(error.TornImage, It.open(t.io, tmp.dir, "i", key, a));
        whole[i] ^= 1;
    }
}
