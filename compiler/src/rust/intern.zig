//! Concurrent, append-only interning of word or byte strings. Equal content
//! has equal ids for the life of the session. Reading by id takes no lock.
const std = @import("std");
const Lock = @import("../fast/sync.zig").Lock;
const A = std.mem.Allocator;

/// `known[i]` always has id `i`, so callers can switch on constants.
pub fn Interner(comptime T: type, comptime known: []const []const T) type {
    return struct {
        const Self = @This();
        const shard_count = 64;
        const Row = struct { ptr: [*]const T, len: u32 };
        const Shard = struct {
            lock: Lock = .{},
            arena: std.heap.ArenaAllocator,
            /// Open addressing over ids, `empty` when free. Full hashes sit beside.
            ids: []u32 = &.{},
            hashes: []u32 = &.{},
            used: u32 = 0,
            rows: u32 = 0,
            /// Segment k holds 64 << k rows and never moves.
            segments: [21]std.atomic.Value(?[*]Row) = @splat(.init(null)),
        };
        const empty = std.math.maxInt(u32);

        shards: [shard_count]Shard align(std.atomic.cache_line),

        pub fn init(self: *Self, a: A) A.Error!void {
            for (&self.shards) |*s| s.* = .{ .arena = .init(a) };
            errdefer self.deinit();
            for (known, 0..) |item, i| {
                const h = hash(item);
                const s = &self.shards[shardOf(h)];
                if (find(s, h, item) != null) unreachable; // `known` has a duplicate
                try insert(s, h, @intCast(i));
            }
        }

        pub fn deinit(self: *Self) void {
            for (&self.shards) |*s| s.arena.deinit();
        }

        pub fn get(self: *const Self, id: u32) []const T {
            if (id < known.len) return known[id];
            const n = id - @as(u32, @intCast(known.len));
            const row = self.shards[n % shard_count].segments[segment(n / shard_count)].load(.acquire).?[offset(n / shard_count)];
            return row.ptr[0..row.len];
        }

        pub fn intern(self: *Self, item: []const T) A.Error!u32 {
            const h = hash(item);
            const at = shardOf(h);
            const s = &self.shards[at];
            s.lock.lock();
            defer s.lock.unlock();
            if (find(s, h, item)) |id| return id;
            const a = s.arena.allocator();
            const k = segment(s.rows);
            const rows = s.segments[k].load(.monotonic) orelse blk: {
                const fresh = try a.alloc(Row, @as(usize, 64) << @intCast(k));
                s.segments[k].store(fresh.ptr, .release);
                break :blk fresh.ptr;
            };
            const copy = try a.dupe(T, item);
            rows[offset(s.rows)] = .{ .ptr = copy.ptr, .len = @intCast(copy.len) };
            const id = s.rows * shard_count + at + @as(u32, @intCast(known.len));
            try insert(s, h, id);
            s.rows += 1;
            return id;
        }

        fn hash(item: []const T) u64 {
            return std.hash.Wyhash.hash(0, std.mem.sliceAsBytes(item));
        }
        fn shardOf(h: u64) u32 {
            return @intCast(h >> 58);
        }
        fn segment(row: u32) u32 {
            return std.math.log2_int(u32, row / 64 + 1);
        }
        fn offset(row: u32) u32 {
            return row - 64 * ((@as(u32, 1) << @intCast(segment(row))) - 1);
        }
        /// Only for rows of this shard, under its lock.
        fn stored(s: *const Shard, id: u32) []const T {
            if (id < known.len) return known[id];
            const n = (id - @as(u32, @intCast(known.len))) / shard_count;
            const row = s.segments[segment(n)].load(.monotonic).?[offset(n)];
            return row.ptr[0..row.len];
        }
        fn find(s: *const Shard, h: u64, item: []const T) ?u32 {
            if (s.ids.len == 0) return null;
            const mask = s.ids.len - 1;
            var i = @as(usize, @truncate(h)) & mask;
            while (s.ids[i] != empty) : (i = (i + 1) & mask) {
                if (s.hashes[i] == @as(u32, @truncate(h)) and std.mem.eql(T, stored(s, s.ids[i]), item)) return s.ids[i];
            }
            return null;
        }
        fn insert(s: *Shard, h: u64, id: u32) A.Error!void {
            if ((s.used + 1) * 4 > s.ids.len * 3) {
                const a = s.arena.allocator();
                const size = @max(64, s.ids.len * 2);
                const ids = try a.alloc(u32, size);
                const hashes = try a.alloc(u32, size);
                @memset(ids, empty);
                for (s.ids, s.hashes) |old, low| if (old != empty) place(ids, hashes, low, old);
                s.ids = ids;
                s.hashes = hashes;
            }
            place(s.ids, s.hashes, @truncate(h), id);
            s.used += 1;
        }
        fn place(ids: []u32, hashes: []u32, low: u32, id: u32) void {
            const mask = ids.len - 1;
            var i = @as(usize, low) & mask;
            while (ids[i] != empty) i = (i + 1) & mask;
            ids[i] = id;
            hashes[i] = low;
        }
    };
}

test "rust.intern ids are stable across growth and threads" {
    const t = std.testing;
    const Words = Interner(u32, &.{ &.{}, &.{ 7, 7 } });
    const words = try t.allocator.create(Words);
    defer t.allocator.destroy(words);
    try words.init(std.heap.smp_allocator);
    defer words.deinit();
    try t.expectEqual(0, try words.intern(&.{}));
    try t.expectEqual(1, try words.intern(&.{ 7, 7 }));
    const n = 20_000;
    const Job = struct {
        fn run(w: *Words, out: []u32) void {
            for (out, 0..) |*id, i| id.* = w.intern(&.{ @intCast(i), 3 }) catch std.math.maxInt(u32);
        }
    };
    const out = try t.allocator.alloc([n]u32, 4);
    defer t.allocator.free(out);
    var threads: [4]std.Thread = undefined;
    for (&threads, out) |*th, *o| th.* = try .spawn(.{}, Job.run, .{ words, o });
    for (threads) |th| th.join();
    for (0..n) |i| {
        for (out[1..]) |o| try t.expectEqual(out[0][i], o[i]);
        try t.expectEqualSlices(u32, &.{ @intCast(i), 3 }, words.get(out[0][i]));
    }
}
