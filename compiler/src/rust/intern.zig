//! Append-only interning of word or byte strings. Equal content has equal ids
//! for the life of the session.
//!
//! An id is an address: chunk number and word offset. Reading an item touches
//! the chunk directory, which stays in L1, and the item itself. Finding an item
//! that exists takes no lock, whatever other threads insert.
const std = @import("std");
const general = @import("../fast/general.zig").general;
const dense = @import("../store/dense.zig");
const Lock = @import("../fast/sync.zig").Lock;
const Arena = @import("../fast/arena.zig");
const A = std.mem.Allocator;
const Atomic = std.atomic.Value;

/// Results of walks over terms, by what went in. Another walk takes the place of an older one.
pub const Beside = struct {
    const bits = 12;
    const places = 1 << bits;
    const Table = struct { keys: [places]u64, results: [places]u32 };
    /// Most interners live for one question. The table is for those that see many.
    const worth = 1 << 8;
    walks: u32 = 0,
    table: ?*Table = null,

    inline fn place(key: u64) usize {
        return @intCast((key *% 0x9e37_79b9_7f4a_7c15) >> (@bitSizeOf(u64) - bits));
    }
    /// `key` is not 0.
    pub inline fn get(b: *const Beside, key: u64) ?u32 {
        const t = b.table orelse return null;
        const i = place(key);
        return if (t.keys[i] == key) t.results[i] else null;
    }
    pub fn put(b: *Beside, arena: A, key: u64, result: u32) A.Error!void {
        const t = b.table orelse {
            b.walks += 1;
            if (b.walks < worth) return;
            b.table = try arena.create(Table);
            @memset(&b.table.?.keys, 0);
            return;
        };
        const i = place(key);
        t.keys[i] = key;
        t.results[i] = result;
    }
};

/// `single` belongs to one thread at a time and has no locks.
pub const Sharing = enum { shared, single };

/// `known[i]` always has id `i`, so callers can switch on constants. Ids have `id_bits` bits.
pub fn Interner(comptime T: type, comptime id_bits: u5, comptime known: []const []const T, comptime sharing: Sharing) type {
    return struct {
        const Self = @This();
        /// `NoNumbers`: every id is taken.
        pub const Error = A.Error || error{NoNumbers};
        const chunk_bits = 14;
        const chunk_words = 1 << chunk_bits;
        /// Written whole by `init` when shared, so it has no place that no id reaches. A single one leaves it: most live
        /// for one question, and only a term that exists is looked up.
        pub const max_chunks = 1 << (id_bits - chunk_bits);
        const shard_bits = if (sharing == .shared) 6 else 0;
        const Id = @Int(.unsigned, id_bits);
        /// Of the slot that has no item.
        const empty = std.math.maxInt(Id);
        const Tag = @Int(.unsigned, 32 - @as(u6, id_bits));
        comptime {
            // Chunk 0 is never allocated: its ids are the known items.
            std.debug.assert(known.len < chunk_words);
        }

        const Entry = packed struct(u32) { id: Id = empty, tag: Tag = std.math.maxInt(Tag) };
        const Table = struct {
            slots: []Atomic(u32),
            pub const changes = true;
            pub fn imaged(table: *const Table, w: anytype, at: usize) @TypeOf(w.*).Error!void {
                w.point(at + @offsetOf(Table, "slots"), try w.again(Atomic(u32), table.slots));
            }
        };
        const Shard = struct {
            /// Replaced when it grows. A reader of an old table can only miss,
            /// and a miss looks again under the lock.
            table: Atomic(?*Table) = .init(null),
            lock: Lock = .{},
            used: u32 = 0,
            /// The id of the next item, and the free words after it in its chunk.
            next: u32 = 0,
            left: u32 = 0,
        };
        const Padded = struct { shard: Shard align(std.atomic.cache_line) = .{} };

        arena: Arena,
        /// What the owner of a `single` one remembers about ids. It goes when they do.
        beside: if (sharing == .single) Beside else void = if (sharing == .single) .{} else {},
        next_chunk: Atomic(u32) = .init(1),
        shards: [1 << shard_bits]Padded = @splat(.{}),
        chunks: [max_chunks]Atomic(?[*]u32) = @splat(.init(null)),

        pub fn init(self: *Self, a: A) A.Error!void {
            self.arena = .init(a);
            self.beside = if (sharing == .single) .{} else {};
            self.next_chunk = .init(1);
            self.shards = @splat(.{});
            if (sharing == .shared) self.chunks = @splat(.init(null));
            errdefer self.deinit();
            for (known, 0..) |item, i| {
                const h = hash(item);
                const s = self.shardOf(h);
                if (self.find(s, h, item) != null) unreachable; // `known` has a duplicate
                try self.insert(s, h, @intCast(i));
            }
        }

        pub fn deinit(self: *Self) void {
            self.arena.deinit();
        }

        pub fn allocator(self: *const Self) A {
            return self.arena.child_allocator;
        }

        pub inline fn get(self: *const Self, id: u32) []const T {
            if (id < known.len) return known[id];
            // Whoever handed over the id published the chunk and the item first.
            const words = self.placeOf(id);
            return @as([*]const T, @ptrCast(words + 1))[0..words[0]];
        }

        inline fn placeOf(self: *const Self, id: u32) [*]u32 {
            return self.chunks[id >> chunk_bits].load(.monotonic).? + (id & (chunk_words - 1));
        }

        pub fn intern(self: *Self, item: []const T) Error!u32 {
            const h = hash(item);
            const s = self.shardOf(h);
            if (self.find(s, h, item)) |id| return id;
            if (sharing == .shared) s.lock.lock();
            defer if (sharing == .shared) s.lock.unlock();
            if (sharing == .shared) if (self.find(s, h, item)) |id| return id;
            const id = try self.append(s, item);
            try self.insert(s, h, id);
            return id;
        }

        fn append(self: *Self, s: *Shard, item: []const T) Error!u32 {
            const len = std.math.cast(u32, item.len) orelse return error.OutOfMemory;
            const need = 1 + (std.math.divCeil(usize, item.len * @sizeOf(T), 4) catch unreachable);
            const id = if (need > chunk_words)
                // Longer than a chunk: neighbouring chunks in one piece, all its own.
                try self.reserve(std.math.divCeil(usize, need, chunk_words) catch unreachable)
            else blk: {
                if (need > s.left) {
                    s.next = try self.reserve(1);
                    s.left = chunk_words;
                }
                defer s.next += @intCast(need);
                s.left -= @intCast(need);
                break :blk s.next;
            };
            // Only an empty item fits into the last word of all.
            if (id == empty) return error.NoNumbers;
            const words = self.placeOf(id);
            words[0] = len;
            @memcpy(@as([*]T, @ptrCast(words + 1))[0..item.len], item);
            return id;
        }

        /// The first id of `n` new chunks.
        fn reserve(self: *Self, n: usize) Error!u32 {
            var first = self.next_chunk.load(.monotonic);
            if (n > max_chunks - first) return error.NoNumbers;
            const words = try self.arena.allocator().alloc(u32, n * chunk_words);
            // Never past the end, because an image takes all chunks before `next_chunk`.
            while (self.next_chunk.cmpxchgWeak(first, first + @as(u32, @intCast(n)), .monotonic, .monotonic)) |now| {
                first = now;
                if (n > max_chunks - first) return error.NoNumbers;
            }
            for (self.chunks[first..][0..n], 0..) |*chunk, i| chunk.store(words.ptr + i * chunk_words, .monotonic);
            return first << chunk_bits;
        }

        /// Whether the word at `at` can change when an item is added: all that `imaged` never leaves to the layer below.
        pub fn changes(self: *const Self, at: usize) bool {
            if (at -% @intFromPtr(self) < @sizeOf(Self)) return true;
            for (&self.shards) |*s| if (s.shard.table.load(.monotonic)) |table|
                if (at -% @intFromPtr(table.slots.ptr) < table.slots.len * @sizeOf(u32)) return true;
            return false;
        }

        /// For `store/heap_image.zig`. Nobody adds meanwhile.
        pub fn imaged(self: *const Self, w: anytype, at: usize) @TypeOf(w.*).Error!void {
            try w.later(Arena, at + @offsetOf(Self, "arena"), 1);
            try w.later(Padded, at + @offsetOf(Self, "shards"), self.shards.len);
            // Whoever maps it starts new chunks, so a layer above can point into these.
            if (@TypeOf(w.*).closes) for (0..self.shards.len) |i| {
                w.view(Shard, at + @offsetOf(Self, "shards") + i * @sizeOf(Padded) + @offsetOf(Padded, "shard")).left = 0;
            };
            // Chunks in a row stay in a row: a long item lies in several.
            const chunk = chunk_words * @sizeOf(u32);
            const n = self.next_chunk.load(.monotonic);
            var from: usize = 1;
            while (from < n and w.isBelow(@intFromPtr(self.chunks[from].load(.monotonic).?))) from += 1;
            const start = try w.room((n - from) * chunk, @alignOf(u32));
            for (from..n) |i| {
                const to = start + (i - from) * chunk;
                @memcpy(w.file.bytes()[to..][0..chunk], dense.bytes(self.chunks[i].load(.monotonic).?[0..chunk_words]));
                w.point(at + @offsetOf(Self, "chunks") + i * @sizeOf(usize), to);
            }
        }

        const k0 = 0x9e37_79b9_7f4a_7c15;
        const k1 = 0xe703_7ed1_a0b4_28db;
        fn mix(x: u64, y: u64) u64 {
            const r = std.math.mulWide(u64, x, y);
            return @as(u64, @truncate(r)) ^ @as(u64, @truncate(r >> 64));
        }
        fn hash(item: []const T) u64 {
            if (T != u32) return std.hash.Wyhash.hash(0, dense.bytes(item));
            // Terms are a few words long, where a general hash is mostly set-up.
            var h: u64 = item.len *% k1;
            var i: usize = 0;
            while (i + 1 < item.len) : (i += 2) h = mix(h ^ (item[i] | @as(u64, item[i + 1]) << 32) ^ k0, k1);
            if (i < item.len) h = mix(h ^ item[i] ^ k0, k1);
            return mix(h ^ k1, k0);
        }
        fn shardOf(self: *Self, h: u64) *Shard {
            return &self.shards[if (shard_bits == 0) 0 else h >> (64 - shard_bits)].shard;
        }
        fn tagOf(h: u64) Tag {
            return @truncate(h >> 26);
        }
        fn same(x: []const T, y: []const T) bool {
            if (T != u32) return std.mem.eql(T, x, y);
            if (x.len != y.len) return false;
            // A few words: shorter than the call of a general comparison.
            for (x, y) |p, q| if (p != q) return false;
            return true;
        }
        fn find(self: *const Self, s: *const Shard, h: u64, item: []const T) ?u32 {
            const slots = (s.table.load(.acquire) orelse return null).slots;
            const tag: u32 = @bitCast(Entry{ .id = 0, .tag = tagOf(h) });
            var i = @as(usize, @truncate(h)) & (slots.len - 1);
            while (true) : (i = (i + 1) & (slots.len - 1)) {
                const word = slots[i].load(.acquire);
                // The id alone where the tags agree: one comparison decides on most slots.
                const id = word ^ tag;
                if (id <= empty) {
                    if (id == empty) return null;
                    if (same(self.get(id), item)) return id;
                } else if (word == @as(u32, @bitCast(Entry{}))) return null;
            }
        }
        /// Under the lock of the shard.
        fn insert(self: *Self, s: *Shard, h: u64, id: u32) A.Error!void {
            var table = s.table.load(.monotonic);
            if (table == null or (s.used + 1) * 4 > table.?.slots.len * 3) {
                const a = self.arena.allocator();
                const bigger = try a.create(Table);
                bigger.* = .{ .slots = try a.alloc(Atomic(u32), if (table) |old| old.slots.len * 2 else 64) };
                @memset(bigger.slots, .init(@bitCast(Entry{})));
                if (table) |old| for (old.slots) |*slot| {
                    const e: Entry = @bitCast(slot.load(.monotonic));
                    if (e.id != empty) place(bigger, hash(self.get(e.id)), e.id);
                };
                s.table.store(bigger, .release);
                table = bigger;
            }
            place(table.?, h, id);
            s.used += 1;
        }
        fn place(table: *Table, h: u64, id: u32) void {
            var i = @as(usize, @truncate(h)) & (table.slots.len - 1);
            while (@as(Entry, @bitCast(table.slots[i].load(.monotonic))).id != empty) i = (i + 1) & (table.slots.len - 1);
            table.slots[i].store(@bitCast(Entry{ .id = @intCast(id), .tag = tagOf(h) }), .release);
        }
    };
}

test "rust.intern ids are stable across growth and threads" {
    const t = std.testing;
    const Words = Interner(u32, 25, &.{ &.{}, &.{ 7, 7 } }, .shared);
    const words = try t.allocator.create(Words);
    defer t.allocator.destroy(words);
    try words.init(general);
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

test "rust.intern items of every length around a chunk survive later ones" {
    const t = std.testing;
    inline for (.{ Sharing.shared, Sharing.single }) |sharing| {
        const Bytes = Interner(u8, 29, &.{""}, sharing);
        const bytes = try t.allocator.create(Bytes);
        defer t.allocator.destroy(bytes);
        try bytes.init(t.allocator);
        defer bytes.deinit();
        const text = try t.allocator.alloc(u8, 200_000);
        defer t.allocator.free(text);
        for (text, 0..) |*c, i| c.* = @truncate(i *% 31 +% i / 256);
        const lengths = [_]usize{ 1, 2, 3, 4, 5, 65_527, 65_531, 65_532, 65_533, 65_536, 131_072, 199_999, 0, 7 };
        var ids: [lengths.len]u32 = undefined;
        for (lengths, &ids) |n, *id| id.* = try bytes.intern(text[0..n]);
        for (lengths, ids) |n, id| {
            try t.expectEqualSlices(u8, text[0..n], bytes.get(id));
            try t.expectEqual(id, try bytes.intern(text[0..n]));
        }
    }
}
