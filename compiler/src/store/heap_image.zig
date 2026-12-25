//! Typed values with all that they point to, as one file that a later process of the same compiler maps and
//! uses at once. Pointers in the file hold the addresses that they have after mapping, so nothing is decoded,
//! and a page that nobody reads costs nothing. The mapping is private: writes to it stay in the process.
//!
//! The copy is made by type. A type that it cannot follow (`anyopaque`, a function, a union without a tag)
//! does not compile, unless its owner handles it:
//! - `pub const unsaved = .{"field"}`: these fields get their default, or zeros;
//! - `pub fn imaged(self: *const T, w: anytype, at: usize) @TypeOf(w.*).Error!void` fixes the copy at `at` itself.
//! - `pub const pointed = .{"field"}`: other values point to these fields, which stay in place.
//! - `pub const changes = true`: see below.
//! Images can lie on each other. One of a higher layer points into the one below, which no longer changes, and holds
//! only what came after it. What still changes in the lower one says `changes`, and the higher one has a copy of it.
//! An allocator becomes the one that `open` is given.
//!
//! The layout is the compiler's own, so the key must hold what decides it: `layout_rules`, `fast/shape.zig` of what the
//! root reaches, and the sources of the types.
//! Two programs with the same key can still number their errors differently. The image has the numbers that its writer
//! used, and another program puts its own in place.
const std = @import("std");
const dense = @import("dense.zig");
const builtin = @import("builtin");
const publication = @import("publication.zig");
const Growing = @import("growing_file.zig").Growing;
const Io = std.Io;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;

pub const Key = [32]u8;
/// What decides the layout of types beside their own sources. Checked builds give some types of the standard library
/// more fields.
pub const layout_rules = fmt.comptimePrint("{s} {t} {t} {t} {} {}", .{
    builtin.zig_version_string, builtin.cpu.arch, builtin.cpu.arch.endian(), builtin.os.tag,
    std.debug.runtime_safety,   builtin.is_test,
});

/// Far from where a system puts programs, stacks and heaps.
fn baseOf(layer: comptime_int) usize {
    return 0x2000_0000_0000 + layer * 0x100_0000_0000;
}

const magic: u64 = 0x31676d49_7a616c42;
/// The largest of the Mac's processors, so that a program for one of them reads what a program for the other wrote.
const page = @max(heap.page_size_max, 16 << 10);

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
    /// Offsets of the errors, and the number of each error of the set in the program that wrote them.
    errors: u64 = 0,
    errors_len: u64 = 0,
    numbers: u64 = 0,
};

const ErrorNumber = @TypeOf(@intFromError(@as(anyerror, error.OutOfMemory)));

fn numbers(comptime Errors: type) []const ErrorNumber {
    return comptime blk: {
        const names = @typeInfo(Errors).error_set.error_names.?;
        @setEvalBranchQuota(100_000);
        var all: [names.len]ErrorNumber = undefined;
        for (names, &all) |name, *n| n.* = @intFromError(@field(Errors, name));
        const done = all;
        break :blk &done;
    };
}

/// `Above` holds what the values' own files cannot name. `imaged` finds it in `w.above`.
/// `Errors` has every error that a value can hold.
pub fn Writer(comptime Above: type, comptime Errors: type, comptime layer: comptime_int) type {
    return struct {
        const W = @This();
        pub const Error = A.Error || Growing.Error || error{
            /// A pointer to a `pointed` field was met before the value around it.
            ImageOrder,
            /// A value holds an error that `Errors` does not have. `strange` says which.
            ImageError,
        };
        /// Millions of them, so they are small.
        const Origin = struct {
            address: usize,
            len: u32,
            type: u32,

            fn of(comptime T: type, items: []const T) Error!Origin {
                return .{
                    .address = @intFromPtr(items.ptr),
                    .len = std.math.cast(u32, items.len) orelse return error.FileTooBig,
                    .type = identity(T),
                };
            }
        };
        const Task = struct { fix: *const fn (*W, usize) Error!void, at: usize, count: usize, stride: usize };

        /// Whether an image can lie on this one, so that nothing may be added in place.
        pub const closes = layer == 0;

        /// Not an arena: the tables grow to a good part of the image's size, and what they outgrew must go back.
        a: A,
        above: Above,
        /// The mapped images of layers below whose values this one can point to.
        below: []const []const u8 = &.{},
        file: Growing,
        seen: AutoHashMapUnmanaged(Origin, usize) = .empty,
        tasks: ArrayList(Task) = .empty,
        allocators: ArrayList(u64) = .empty,
        errors: ArrayList(u64) = .empty,
        strange: ?anyerror = null,

        pub fn deinit(w: *W) void {
            w.file.deinit();
            w.seen.deinit(w.a);
            w.tasks.deinit(w.a);
            w.allocators.deinit(w.a);
            w.errors.deinit(w.a);
        }

        fn address(at: usize) usize {
            return baseOf(layer) +% at;
        }

        /// Different for each type, because no program has 4 GiB of variables.
        fn identity(comptime T: type) u32 {
            const Unique = struct {
                const Of = T;
                var byte: u8 = 0;
            };
            return @truncate(@intFromPtr(&Unique.byte));
        }

        /// Room for `n` bytes, which are zeros.
        pub fn room(w: *W, n: usize, alignment: usize) Error!usize {
            return w.file.add(n, alignment);
        }

        /// Valid until something is added.
        pub fn view(w: *W, comptime T: type, at: usize) *T {
            return @ptrCast(@alignCast(w.file.bytes()[at..][0..@sizeOf(T)]));
        }

        pub fn point(w: *W, at: usize, to: usize) void {
            w.view(usize, at).* = address(to);
        }

        pub fn allocator(w: *W, at: usize) Error!void {
            w.view([@sizeOf(A)]u8, at).* = @splat(0);
            try w.allocators.append(w.a, at);
        }

        pub fn isBelow(w: *const W, x: usize) bool {
            return for (w.below) |memory| {
                if (x -% @intFromPtr(memory.ptr) < memory.len) break true;
            } else false;
        }

        /// Copies `items` once, unless the layer below has them, and returns where they are.
        pub fn place(w: *W, comptime T: type, items: []const T) Error!usize {
            if (comptime !container(T, "changes")) {
                if (w.isBelow(@intFromPtr(items.ptr))) return @intFromPtr(items.ptr) -% baseOf(layer);
            }
            return w.again(T, items);
        }

        /// As `place`, but the layer below does not count, because these change.
        pub fn again(w: *W, comptime T: type, items: []const T) Error!usize {
            const n = items.len * @sizeOf(T);
            // Short plain values are not worth a row in the table.
            const shared = comptime !plain(T);
            const slot: ?*usize = if (shared or n >= 64) blk: {
                const slot = try w.seen.getOrPut(w.a, try .of(T, items));
                if (slot.found_existing) return slot.value_ptr.*;
                break :blk slot.value_ptr;
            } else null;
            const at = try w.room(n, @alignOf(T));
            if (slot) |s| s.* = at;
            @memcpy(w.file.bytes()[at..], @as([*]const u8, @ptrCast(items.ptr))[0..n]);
            if (comptime container(T, "pointed")) {
                for (items, 0..) |*x, i| {
                    inline for (T.pointed) |name| {
                        const F = @FieldType(T, name);
                        const inner = try w.seen.getOrPut(w.a, .{
                            .address = @intFromPtr(&@field(x, name)),
                            .len = 1,
                            .type = identity(F),
                        });
                        if (inner.found_existing) return error.ImageOrder;
                        inner.value_ptr.* = at + i * @sizeOf(T) + @offsetOf(T, name);
                    }
                }
            }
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
            if (@typeInfo(T) == .error_set) {
                const err: anyerror = w.view(T, at).*;
                if (mem.findScalar(ErrorNumber, numbers(Errors), @intFromError(err)) == null) {
                    w.strange = err;
                    return error.ImageError;
                }
                return w.errors.append(w.a, at);
            }
            if (T == heap.ArenaAllocator) {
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
                            if (comptime !alone(x)) {
                                @compileError("the default of " ++
                                    @typeName(T) ++
                                    "." ++
                                    name ++
                                    " points to something");
                            }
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
                        inline else => |*x| if (comptime !plain(@TypeOf(x.*)))
                            try w.fix(@TypeOf(x.*), at + (@intFromPtr(x) - @intFromPtr(held))),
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
            if (@typeInfo(K) == .pointer and @typeInfo(K).pointer.size == .one) {
                @compileError("the addresses that " ++ @typeName(T) ++ " hashes change");
            }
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
            // The one block that `std.hash_map` would allocate: a map that grows frees all of it, which a
            // checked build fills with a pattern.
            const alignment = comptime @max(@alignOf(Head), @alignOf(K), @alignOf(V));
            const to_keys = mem.alignForward(usize, @sizeOf(Head) + n, @alignOf(K));
            const to_values = mem.alignForward(usize, to_keys + n * @sizeOf(K), @alignOf(V));
            const start = try w.room(mem.alignForward(usize, to_values + n * @sizeOf(V), alignment), alignment);
            const metadata = start + @sizeOf(Head);
            @memcpy(w.file.bytes()[metadata..][0..n], @as([*]const u8, @ptrCast(from))[0..n]);
            try w.column(K, start + to_keys, head.keys[0..n], from);
            try w.column(V, start + to_values, head.values[0..n], from);
            w.view(Head, start).capacity = n;
            w.point(start + @offsetOf(Head, "keys"), start + to_keys);
            w.point(start + @offsetOf(Head, "values"), start + to_values);
            w.point(at + @offsetOf(T, "metadata"), metadata);
        }

        /// The used ones among `items`. The others are undefined and become zeros.
        fn column(w: *W, comptime T: type, at: usize, items: []const T, used: anytype) Error!void {
            if (@sizeOf(T) == 0) return;
            for (items, used, 0..) |*x, meta, i| {
                if (meta.isUsed()) {
                    const here = at + i * @sizeOf(T);
                    w.view(T, here).* = x.*;
                    try w.later(T, here, 1);
                }
            }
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
                @memcpy(w.file.bytes()[here..][0 .. n * @sizeOf(F)], mem.sliceAsBytes(old));
                try w.later(F, here, n);
            }
            w.view(T, at).* = layout;
            w.point(at + @offsetOf(T, "bytes"), start);
        }

        /// Everything that `root` reaches. Nothing may change it meanwhile. Returns the sum.
        pub fn image(w: *W, key: Key, comptime T: type, root: *const T) Error!u64 {
            // Empty slices point to the page after the header, which so exists.
            _ = try w.room(page, page);
            const at = try w.place(T, root[0..1]);
            while (w.tasks.pop()) |task| for (0..task.count) |i| try task.fix(w, task.at + i * task.stride);
            const list = try w.room(w.allocators.items.len * 8, 8);
            @memcpy(w.file.bytes()[list..], dense.bytes(w.allocators.items));
            const errors = try w.room(w.errors.items.len * 8, 8);
            @memcpy(w.file.bytes()[errors..], dense.bytes(w.errors.items));
            const own = try w.room(numbers(Errors).len * @sizeOf(ErrorNumber), 8);
            @memcpy(w.file.bytes()[own..], dense.bytes(numbers(Errors)));
            // Whole pages, so that reading past the last object cannot leave the file.
            _ = try w.room(0, page);
            w.view(Header, 0).* = .{
                .key = key,
                .len = w.file.len,
                .root = at,
                .allocators = list,
                .allocators_len = w.allocators.items.len,
                .errors = errors,
                .errors_len = w.errors.items.len,
                .numbers = own,
            };
            const right = sum(w.file.bytes());
            w.view(Header, 0).sum = right;
            return right;
        }
    };
}

/// A value of the layer below that changes. The program that maps this one puts it back there.
pub fn Grown(comptime T: type) type {
    return struct {
        it: *T,

        pub fn imaged(self: *const @This(), w: anytype, at: usize) @TypeOf(w.*).Error!void {
            w.point(at, try w.again(T, self.it[0..1]));
        }
    };
}

fn sum(bytes: []const u8) u64 {
    // Not XxHash3: the standard library's takes twenty times as long, which was half the cost of writing an image.
    return std.hash.Wyhash.hash(0, bytes[@sizeOf(u64)..]);
}

/// Adding up the whole file takes longer than a small build. So the file `NAME.seal` holds the sum of the image that
/// was found right, with the size, the inode and the times of its file. No program can change a file and keep its `ctime`.
const Seal = extern struct {
    sum: u64,
    size: u64,
    inode: u64,
    mtime: i64,
    ctime: i64,

    fn of(io: Io, file: Io.File, right: u64) !Seal {
        const stat = try file.stat(io);
        return .{
            .sum = right,
            .size = stat.size,
            .inode = @intCast(stat.inode),
            .mtime = @truncate(stat.mtime.nanoseconds),
            .ctime = @truncate(stat.ctime.nanoseconds),
        };
    }
};

const SealName = struct { bytes: [256]u8 = undefined };

fn sealName(buf: *SealName, name: []const u8) ![]const u8 {
    return fmt.bufPrint(&buf.bytes, "{s}.seal", .{name}) catch error.NameTooLong;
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
    return mem.eql(u8, found, dense.one(&it));
}

fn container(comptime T: type, comptime name: []const u8) bool {
    return switch (@typeInfo(T)) {
        .@"struct", .@"union", .@"enum", .@"opaque" => @hasDecl(T, name),
        else => false,
    };
}

fn unsaved(comptime T: type, comptime name: []const u8) bool {
    if (!container(T, "unsaved")) return false;
    for (T.unsaved) |x| if (mem.eql(u8, x, name)) return true;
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
        // Each program numbers its errors in its own way.
        .error_set, .error_union => false,
        else => true,
    };
}

/// Gives the errors of an image that another program wrote the numbers of this one. Almost no image needs it, and one
/// that does costs a page for each place.
fn renumber(memory: []align(heap.page_size_min) u8, head: *const Header, own: []const ErrorNumber) !void {
    const theirs = @as([*]const ErrorNumber, @ptrCast(@alignCast(memory.ptr + head.numbers)))[0..own.len];
    if (mem.eql(ErrorNumber, theirs, own)) return;
    const places = @as([*]const u64, @ptrCast(@alignCast(memory.ptr + head.errors)))[0..head.errors_len];
    for (places) |at| {
        const n: *ErrorNumber = @ptrCast(@alignCast(memory.ptr + at));
        n.* = own[mem.findScalar(ErrorNumber, theirs, n.*) orelse return error.TornImage];
    }
}

pub fn Image(comptime T: type, comptime Errors: type, comptime layer: comptime_int) type {
    return struct {
        memory: []align(heap.page_size_min) u8,
        root: *T,
        /// Has a shared lock while the image is open, so that nobody removes it.
        file: Io.File,
        io: Io,

        /// Null when there is none. An error names what is wrong with the one there is.
        /// `a` stands where the saved values held an allocator.
        pub fn open(io: Io, dir: Io.Dir, name: []const u8, key: Key, a: A) !?@This() {
            if (builtin.os.tag == .windows) return error.GapImageMapping;
            const file = dir.openFile(io, name, .{
                .lock = .shared,
                .lock_nonblocking = true,
            }) catch |err| switch (err) {
                // Somebody who has it alone is removing it.
                error.FileNotFound, error.WouldBlock => return null,
                else => return err,
            };
            errdefer file.close(io);
            const size = std.math.cast(usize, try file.length(io)) orelse return error.TornImage;
            if (size < page or size % page != 0) return error.TornImage;
            // A hint: the system never replaces a mapping that is there.
            const memory = try std.posix.mmap(
                @ptrFromInt(baseOf(layer)),
                size,
                .{ .READ = true, .WRITE = true },
                .{ .TYPE = .PRIVATE },
                file.handle,
                0,
            );
            errdefer std.posix.munmap(memory);
            const head: *const Header = @ptrCast(memory.ptr);
            if (head.magic != magic or head.len != size) return error.TornImage;
            if (!mem.eql(u8, &head.key, &key)) return error.OtherImage;
            if (@intFromPtr(memory.ptr) != baseOf(layer)) return error.ImageAddressTaken;
            if (!try sealed(io, dir, name, file, head.sum)) {
                if (head.sum != sum(memory)) return error.TornImage;
                try seal(io, dir, name, file, head.sum);
            }
            const sites = @as([*]const u64, @ptrCast(@alignCast(memory.ptr + head.allocators)))[0..head.allocators_len];
            for (sites) |at| @as(*A, @ptrCast(@alignCast(memory.ptr + at))).* = a;
            try renumber(memory, head, numbers(Errors));
            return .{ .memory = memory, .root = @ptrCast(@alignCast(memory.ptr + head.root)), .file = file, .io = io };
        }

        /// Of the bytes in the file, for the key of an image on this one.
        pub fn identity(self: @This()) u64 {
            return @as(*const Header, @ptrCast(self.memory.ptr)).sum;
        }

        /// How many words differ from `file`, which this was mapped from, but for those that `open` sets and those that `free.changes`.
        pub fn changed(self: @This(), a: A, file: []const u8, free: anytype) !usize {
            const head: *const Header = @ptrCast(self.memory.ptr);
            var set: AutoHashMapUnmanaged(usize, void) = .empty;
            defer set.deinit(a);
            for (@as(
                [*]const u64,
                @ptrCast(@alignCast(self.memory.ptr + head.allocators)),
            )[0..head.allocators_len]) |at| {
                for (0..@sizeOf(A) / 8) |i| try set.put(a, at / 8 + i, {});
            }
            for (@as([*]const u64, @ptrCast(@alignCast(self.memory.ptr + head.errors)))[0..head.errors_len]) |at| {
                try set.put(a, at / 8, {});
            }
            if (file.len != self.memory.len) return error.OtherImage;
            var n: usize = 0;
            var at: usize = 0;
            while (at < file.len) : (at += 8) {
                if (mem.eql(u8, file[at..][0..8], self.memory[at..][0..8]) or set.contains(at / 8)) continue;
                n += @intFromBool(!free.changes(@intFromPtr(self.memory.ptr) + at));
            }
            return n;
        }

        pub fn close(self: @This()) void {
            // `open` makes none there.
            if (builtin.os.tag == .windows) return;
            std.posix.munmap(self.memory);
            self.file.close(self.io);
        }

        /// A reader sees the old file or the whole new one, whatever ends this process. Returns the size.
        /// `expected` is the size, if known.
        pub fn save(
            above: anytype,
            strange: *?anyerror,
            below: []const []const u8,
            a: A,
            io: Io,
            dir: Io.Dir,
            name: []const u8,
            key: Key,
            root: *const T,
            expected: usize,
        ) !usize {
            var w: Writer(@TypeOf(above), Errors, layer) = .{
                .a = a,
                .above = above,
                .below = below,
                .file = try .init(io, dir, name, expected),
            };
            defer w.deinit();
            const own = w.image(key, T, root) catch |err| {
                strange.* = w.strange;
                return err;
            };
            // A power cut cannot leave the name without the bytes, so the seal below stays true.
            try w.file.publish();
            const file = try dir.openFile(io, name, .{});
            defer file.close(io);
            // Another build may have replaced it since. That image is checked by whoever opens it.
            var head: Header = undefined;
            if (try file.readPositionalAll(io, mem.asBytes(&head), 0) == @sizeOf(Header) and head.sum == own) {
                try seal(io, dir, name, file, own);
            }
            return w.file.len;
        }
    };
}

test "store.heap_image a mapped copy equals the original and can grow" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const Node = struct {
        next: ?*@This() = null,
        name: []const u8,
        by: AutoHashMapUnmanaged(u32, []const u8) = .empty,
    };
    const Value = union(enum) { none, node: *Node, list: []const []const u8, pair: struct { u32, ?[:0]const u8 } };
    const Row = struct { id: u8, value: Value };
    const Root = struct {
        pub const unsaved = .{"read"};
        pub const pointed = .{"open"};
        a: A,
        inner: ?*ArrayList(u64) = null,
        read: *const fn () void,
        rows: std.MultiArrayList(Row) = .empty,
        same: []const Value,
        open: ArrayList(u64) = .empty,
        nothing: []const Node = &.{},
        tight: AutoHashMapUnmanaged(u8, u8) = .empty,
        after: []const u8 = "after",
        fn call() void {}
    };
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var x: Node = .{ .name = "x" };
    var y: Node = .{ .name = "y", .next = &x };
    x.next = &y;
    for (0..100) |i| try x.by.put(a, @intCast(i), try fmt.allocPrint(a, "{d}", .{i}));
    const values = [_]Value{ .none, .{ .node = &x }, .{ .list = &.{ "a", "", "bc" } }, .{ .pair = .{ 7, "z" } } };
    var root: Root = .{ .a = a, .read = Root.call, .same = &values };
    for (values, 0..) |v, i| try root.rows.append(a, .{ .id = @intCast(i), .value = v });
    try root.open.append(a, 5);
    root.inner = &root.open;
    // A copy has no more room than it needs, so its block ends in padding.
    var one: AutoHashMapUnmanaged(u8, u8) = .empty;
    try one.put(a, 1, 1);
    root.tight = try one.clone(a);

    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const It = Image(Root, error{ One, Two }, 0);
    var strange: ?anyerror = null;
    const key: Key = @splat(1);
    try t.expectEqual(null, try It.open(t.io, tmp.dir, "i", key, a));
    const size = try It.save({}, &strange, &.{}, t.allocator, t.io, tmp.dir, "i", key, &root, 0);
    // The second generation is a copy of the mapped first one.
    for (0..2) |_| {
        const image = (try It.open(t.io, tmp.dir, "i", key, a)).?;
        defer image.close();
        const r = image.root;
        for (0..100) |i| {
            if (r.same[1].node.by.get(@intCast(i))) |s| {
                try t.expectEqual(i, try fmt.parseInt(usize, s, 10));
            } else {
                return error.Missing;
            }
        }
        try t.expectEqual(r.same[1].node, r.rows.get(1).value.node);
        try t.expectEqual(r.same[1].node, r.same[1].node.next.?.next.?);
        try t.expectEqualStrings("bc", r.rows.get(2).value.list[2]);
        try t.expectEqual(0, r.rows.get(2).value.list[1].len);
        try t.expectEqualStrings("z", r.same[3].pair[1].?);
        try t.expectEqual(0, r.nothing.len);
        try r.open.append(r.a, 6);
        try r.rows.append(r.a, .{ .id = 9, .value = .none });
        try r.same[1].node.by.put(r.a, 100, "100");
        // It frees the old block, which is filled with a pattern.
        for (2..40) |i| try r.tight.put(r.a, @intCast(i), 0);
        try t.expectEqualStrings("after", r.after);
        try t.expectEqual(5, r.open.items[0]);
        try t.expectEqual(&r.open, r.inner.?);
        // One at a time: every image has the same address.
        try t.expectError(error.ImageAddressTaken, It.open(t.io, tmp.dir, "i", key, a));
        _ = try It.save({}, &strange, &.{}, t.allocator, t.io, tmp.dir, "i", key, r, 0);
    }
    const image = (try It.open(t.io, tmp.dir, "i", key, a)).?;
    try t.expectEqual(3, image.root.open.items.len);
    try t.expectEqual(6, image.root.rows.len);
    image.close();
    try t.expectError(error.OtherImage, It.open(t.io, tmp.dir, "i", @splat(2), a));
    // Without the seal, or with a wrong one, the image itself is checked.
    for ([_]?[]const u8{ null, "", &@as([41]u8, @splat('x')) }) |bad| {
        if (bad) |data| {
            try tmp.dir.writeFile(t.io, .{ .sub_path = "i.seal", .data = data });
        } else {
            try tmp.dir.deleteFile(t.io, "i.seal");
        }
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

/// The system as a process sees it that ends at its step number `left`, where a file is made, grows, is written or gets
/// its name: a write is torn, and nothing after it happens, not even the removal of a temporary file.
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
        table.fileSetLength = grow;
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
        const torn = try under.vtable.operate(data, .{ .file_write_streaming = .{
            .file = it.file_write_streaming.file,
            .data = &.{first[0 .. first.len / 2]},
        } });
        return .{ .file_write_streaming = if (torn.file_write_streaming) |_| error.NoSpaceLeft else |err| err };
    }

    fn create(
        data: ?*anyopaque,
        dir: Io.Dir,
        path: []const u8,
        o: Io.Dir.CreateFileAtomicOptions,
    ) Io.Dir.CreateFileAtomicError!Io.File.Atomic {
        return if (over()) error.NoSpaceLeft else under.vtable.dirCreateFileAtomic(data, dir, path, o);
    }

    fn grow(data: ?*anyopaque, file: Io.File, n: u64) Io.File.SetLengthError!void {
        return if (over()) error.InputOutput else under.vtable.fileSetLength(data, file, n);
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
    const It = Image(Root, error{ One, Two }, 0);
    var strange: ?anyerror = null;
    const key: Key = @splat(1);
    // The file grows while it is written.
    const words: [100_000]u32 = @splat(3);
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]bool{ false, true }) |replaces| {
        // The new image is found once it has its name, which happens at one step.
        var found = false;
        for (0..100) |steps| {
            var tmp = t.tmpDir(.{});
            defer tmp.cleanup();
            const old: Root = .{ .n = 1, .part = &words };
            if (replaces) _ = try It.save({}, &strange, &.{}, t.allocator, t.io, tmp.dir, "i", key, &old, 0);
            var ended = false;
            {
                const root: Root = .{ .n = 2, .part = &words };
                _ = It.save(
                    {},
                    &strange,
                    &.{},
                    t.allocator,
                    Ending.io(t.io, steps),
                    tmp.dir,
                    "i",
                    key,
                    &root,
                    0,
                ) catch |err| {
                    try t.expect(err == error.NoSpaceLeft or err == error.InputOutput);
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
            _ = try It.save({}, &strange, &.{}, t.allocator, t.io, tmp.dir, "i", key, &next, 0);
            const last = (try It.open(t.io, tmp.dir, "i", key, a)).?;
            defer last.close();
            try t.expectEqual(3, last.root.n);
            if (!ended) {
                // The image is made, grows twice, is cut and renamed. The seal is made, written and renamed.
                try t.expect(found and steps >= 8);
                break;
            }
        } else return error.NeverEnds;
    }
}

test "store.heap_image errors keep their names in a program that numbers them differently" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const Root = struct {
        first: ?anyerror,
        list: []const union(enum) { err: anyerror, n: u32 },
        none: ?anyerror = null,
    };
    const Errors = error{ One, Two };
    const It = Image(Root, Errors, 0);
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const key: Key = @splat(1);
    var strange: ?anyerror = null;
    const root: Root = .{ .first = error.One, .list = &.{ .{ .err = error.Two }, .{ .n = @intFromError(error.One) } } };
    const size = try It.save({}, &strange, &.{}, t.allocator, t.io, tmp.dir, "i", key, &root, 0);

    // As a program would have written it that has the numbers of both the other way round.
    const bytes = try tmp.dir.readFileAllocOptions(
        t.io,
        "i",
        t.allocator,
        .limited(size + 1),
        .fromByteUnits(page),
        null,
    );
    defer t.allocator.free(bytes);
    const head: *Header = @ptrCast(bytes.ptr);
    const theirs: *[2]ErrorNumber = @ptrCast(@alignCast(bytes.ptr + head.numbers));
    mem.swap(ErrorNumber, &theirs[0], &theirs[1]);
    head.sum = sum(bytes);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "i", .data = bytes });
    const image = (try It.open(t.io, tmp.dir, "i", key, t.allocator)).?;
    defer image.close();
    try t.expectEqual(error.Two, image.root.first.?);
    try t.expectEqual(error.One, image.root.list[0].err);
    try t.expectEqual(@as(u32, @intFromError(error.One)), image.root.list[1].n);
    try t.expectEqual(null, image.root.none);

    const other: Root = .{ .first = error.Three, .list = &.{} };
    try t.expectError(
        error.ImageError,
        It.save({}, &strange, &.{}, t.allocator, t.io, tmp.dir, "other", key, &other, 0),
    );
    try t.expectEqual(error.Three, strange.?);
}

test "store.heap_image a layer holds only what the one below does not have, and what changed there" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const Count = struct { n: u32, name: []const u8 };
    const Lower = struct { text: []const u8, count: *Count };
    const Upper = struct { count: Grown(Count), same: *Count, words: []const []const u8 };
    const L = Image(Lower, error{}, 0);
    const U = Image(Upper, error{}, 1);
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const key: Key = @splat(1);
    var strange: ?anyerror = null;
    const long: []const u8 = &@as([1 << 20]u8, @splat(7));
    var first: Count = .{ .n = 1, .name = "one" };
    _ = try L.save({}, &strange, &.{}, t.allocator, t.io, tmp.dir, "l", key, &.{ .text = long, .count = &first }, 0);
    {
        const l = (try L.open(t.io, tmp.dir, "l", key, t.allocator)).?;
        defer l.close();
        l.root.count.n = 2;
        const size = try U.save(
            {},
            &strange,
            &.{l.memory},
            t.allocator,
            t.io,
            tmp.dir,
            "u",
            key,
            &.{ .count = .{ .it = l.root.count }, .same = l.root.count, .words = &.{ l.root.text[4..], "new" } },
            0,
        );
        try t.expect(size < long.len);
    }
    const l = (try L.open(t.io, tmp.dir, "l", key, t.allocator)).?;
    defer l.close();
    const u = (try U.open(t.io, tmp.dir, "u", key, t.allocator)).?;
    defer u.close();
    try t.expectEqual(1, l.root.count.n);
    l.root.count.* = u.root.count.it.*;
    try t.expectEqual(2, u.root.same.n);
    try t.expectEqualStrings("one", u.root.same.name);
    try t.expectEqualStrings(long[4..], u.root.words[0]);
    try t.expectEqualStrings("new", u.root.words[1]);
}
