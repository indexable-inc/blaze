//! Little-endian extent payloads. build returns caller-owned bytes; load
//! borrows an immutable, integrity-checked extent. Keys are u64 ID prefixes.
const std = @import("std");
const Allocator = std.mem.Allocator;
const t = std.testing;
const math = std.math;

fn mix(key: u64) u64 {
    var z = key +% 0x9e3779b97f4a7c15;
    z = (z ^ (z >> 30)) *% 0xbf58476d1ce4e5b9;
    z = (z ^ (z >> 27)) *% 0x94d049bb133111eb;
    return z ^ (z >> 31);
}

fn read(comptime T: type, b: []const u8) T {
    return std.mem.readInt(T, b[0..@sizeOf(T)], .little);
}

fn write(b: []u8, v: anytype) void {
    std.mem.writeInt(@TypeOf(v), b[0..@sizeOf(@TypeOf(v))], v, .little);
}

fn reduce(x: u64, n: usize) usize {
    return @intCast((@as(u128, x) * n) >> 64);
}

const Header = packed struct(u64) {
    tag: u16,
    seed: u8,
    width: u8,
    count: u32,

    fn parse(bytes: []const u8, tag: u16) !Header {
        if (bytes.len < 8) return error.InvalidIndex;
        const h: Header = @bitCast(read(u64, bytes));
        if (h.tag != tag or h.count == 0) return error.InvalidIndex;
        return h;
    }

    fn put(h: Header, b: []u8) void {
        write(b, @as(u64, @bitCast(h)));
    }
};

pub fn RibbonFilter(comptime F: type) type {
    if (F != u8 and F != u16) @compileError("expected u8 or u16");
    return struct {
        const Self = @This();
        const Row = struct { mask: u64 = 0, rhs: F = 0 };
        bytes: []const u8,
        starts: usize,
        seed: u8,

        fn equation(hash: u64) Row {
            return .{ .mask = mix(hash) | 1, .rhs = @truncate(hash) };
        }

        fn size(starts: usize) usize {
            return 8 + (starts + 63) * @sizeOf(F);
        }

        fn cell(i: usize) usize {
            return 8 + i * @sizeOf(F);
        }

        fn dot(bytes: []const u8, i: usize, bits: u64) F {
            var mask = bits;
            var sum: F = 0;
            while (mask != 0) : (mask &= mask - 1) sum ^= read(F, bytes[cell(i + @ctz(mask))..]);
            return sum;
        }

        pub fn build(a: Allocator, keys: []const u64) ![]u8 {
            if (keys.len == 0 or keys.len > math.maxInt(u32) / 2) return error.InvalidCount;
            const starts = keys.len + keys.len / 10;
            const rows = try a.alloc(Row, starts + 63);
            defer a.free(rows);
            const bytes = try a.alloc(u8, size(starts));
            errdefer a.free(bytes);
            retry: for (0..64) |seed| {
                @memset(rows, .{});
                for (keys) |key| {
                    const hash = mix(key ^ seed);
                    var i = reduce(hash, starts);
                    var row = equation(hash);
                    while (rows[i].mask != 0) {
                        row.mask ^= rows[i].mask;
                        row.rhs ^= rows[i].rhs;
                        if (row.mask == 0) {
                            @branchHint(.unlikely);
                            if (row.rhs != 0) continue :retry;
                            break;
                        }
                        const shift: u6 = @intCast(@ctz(row.mask));
                        i += shift;
                        row.mask >>= shift;
                    } else rows[i] = row;
                }
                var i = rows.len;
                while (i != 0) {
                    i -= 1;
                    const row = rows[i];
                    write(bytes[cell(i)..], row.rhs ^ dot(bytes, i, row.mask & ~@as(u64, 1)));
                }
                (Header{
                    .tag = 0x0152,
                    .seed = @intCast(seed),
                    .width = @bitSizeOf(F),
                    .count = @intCast(starts),
                }).put(bytes);
                return bytes;
            }
            return error.Singular;
        }

        pub fn load(bytes: []const u8) !Self {
            const h = try Header.parse(bytes, 0x0152);
            if (h.width != @bitSizeOf(F) or bytes.len != size(h.count)) return error.InvalidIndex;
            return .{ .bytes = bytes, .seed = h.seed, .starts = h.count };
        }

        pub fn contains(self: Self, key: u64) bool {
            const hash = mix(key ^ self.seed);
            const row = equation(hash);
            return dot(self.bytes, reduce(hash, self.starts), row.mask) == row.rhs;
        }
    };
}

pub const PtrHash = struct {
    bytes: []const u8,
    n: usize,
    seed: u8,
    const empty = math.maxInt(usize);

    fn buckets(n: usize) usize {
        return (n * 4 + 12) / 13;
    }

    fn slots(n: usize) usize {
        return n + n / 32;
    }

    fn width(n: usize) usize {
        return if (n <= 65536) 2 else 4;
    }

    fn size(n: usize) usize {
        return 8 + buckets(n) + (slots(n) - n) * width(n);
    }

    fn bucket(hash: u64, n: usize) usize {
        const x = hash >> 32;
        const cube = (((x * x) >> 32) * x) >> 32;
        return ((x + cube) * buckets(n)) >> 33;
    }

    fn slot(hash: u64, pilot: u8, n: usize) usize {
        return reduce(mix(hash ^ mix(pilot)), slots(n));
    }

    fn offset(n: usize, i: usize) usize {
        return 8 + buckets(n) + (i - n) * width(n);
    }

    fn remap(bytes: []const u8, n: usize, i: usize) usize {
        const b = bytes[offset(n, i)..];
        return if (width(n) == 2) read(u16, b) else read(u32, b);
    }

    pub fn load(bytes: []const u8) !PtrHash {
        const h = try Header.parse(bytes, 0x0150);
        const n: usize = h.count;
        if (bytes.len != size(n) or h.width != width(n)) return error.InvalidIndex;
        for (n..slots(n)) |i| if (remap(bytes, n, i) >= n) return error.InvalidIndex;
        return .{ .bytes = bytes, .n = n, .seed = h.seed };
    }

    pub fn lookup(self: PtrHash, key: u64) usize {
        const hash = mix(key ^ self.seed);
        const i = slot(hash, self.bytes[8 + bucket(hash, self.n)], self.n);
        if (i >= self.n) {
            @branchHint(.unlikely);
            return remap(self.bytes, self.n, i);
        }
        return i;
    }

    const Bucket = struct {
        head: usize = empty,
        len: usize = 0,
        next: usize = empty,
    };

    pub fn build(a: Allocator, keys: []const u64) ![]u8 {
        const n = keys.len;
        if (n == 0 or n > math.maxInt(u32)) return error.InvalidCount;
        const table = try a.alloc(Bucket, buckets(n));
        defer a.free(table);
        const links = try a.alloc(usize, n);
        defer a.free(links);
        const owner = try a.alloc(usize, slots(n));
        defer a.free(owner);
        const bytes = try a.alloc(u8, size(n));
        errdefer a.free(bytes);
        retry: for (0..16) |seed| {
            @memset(bytes, 0);
            @memset(owner, empty);
            @memset(table, .{});
            for (keys, 0..) |key, i| {
                const b = &table[bucket(mix(key ^ seed), n)];
                links[i] = b.head;
                b.head = i;
                b.len += 1;
                if (b.len > 64) continue :retry;
            }
            var heads: [65]usize = @splat(empty);
            for (table, 0..) |*b, i| {
                b.next = heads[b.len];
                heads[b.len] = i;
            }
            var fuel = n * 4;
            for (0..64) |level| {
                var first = heads[64 - level];
                while (first != empty) : (first = table[first].next) {
                    var id = first;
                    var previous: usize = empty;
                    while (id != empty) {
                        if (fuel == 0) continue :retry;
                        fuel -= 1;
                        var hashes: [64]u64 = undefined;
                        var k = table[id].head;
                        for (hashes[0..table[id].len]) |*hash| {
                            hash.* = mix(keys[k] ^ seed);
                            k = links[k];
                        }
                        // Prefer free slots, otherwise displace one small bucket.
                        var best: ?u8 = null;
                        var victim: usize = empty;
                        pilots: for (0..256) |step| {
                            const p: u8 = @truncate(step + fuel);
                            var other: usize = empty;
                            var positions: [64]usize = undefined;
                            for (hashes[0..table[id].len], 0..) |hash, j| {
                                const pos = slot(hash, p, n);
                                for (positions[0..j]) |old| if (old == pos) continue :pilots;
                                positions[j] = pos;
                                const o = owner[pos];
                                if (o != empty) {
                                    if (o == previous or (other != empty and other != o)) continue :pilots;
                                    other = o;
                                }
                            }
                            if (other == empty or victim == empty or table[other].len < table[victim].len) {
                                best = p;
                                victim = other;
                                if (other == empty) break;
                            }
                        }
                        const p = best orelse continue :retry;
                        if (victim != empty) {
                            k = table[victim].head;
                            while (k != empty) : (k = links[k]) {
                                owner[slot(mix(keys[k] ^ seed), bytes[8 + victim], n)] = empty;
                            }
                        }
                        bytes[8 + id] = p;
                        for (hashes[0..table[id].len]) |hash| owner[slot(hash, p, n)] = id;
                        previous = id;
                        id = victim;
                    }
                }
            }
            var hole: usize = 0;
            for (n..slots(n)) |i| {
                if (owner[i] == empty) continue;
                while (owner[hole] != empty) hole += 1;
                const b = bytes[offset(n, i)..];
                if (width(n) == 2) write(b, @as(u16, @intCast(hole))) else write(b, @as(u32, @intCast(hole)));
                hole += 1;
            }
            (Header{
                .tag = 0x0150,
                .seed = @intCast(seed),
                .width = @intCast(width(n)),
                .count = @intCast(n),
            }).put(bytes);
            return bytes;
        }
        return error.PlacementFailed;
    }
};

/// Anchored rational lines. Intersect the feasible slope intervals until
/// empty, then start a new line. The sorted keys stay in the parent extent.
pub const RePgm = struct {
    bytes: []const u8,
    epsilon: usize,
    n: usize,
    const Slope = struct {
        dy: u32 = 0,
        dx: u64 = 1,

        fn less(a: Slope, b: Slope) bool {
            return @as(u128, a.dy) * b.dx < @as(u128, b.dy) * a.dx;
        }
    };
    const stride = 24;

    pub fn build(a: Allocator, keys: []const u64, epsilon: u8) ![]u8 {
        if (keys.len == 0 or keys.len > math.maxInt(u32) - 255) return error.InvalidCount;
        var out: std.ArrayList(u8) = .empty;
        errdefer out.deinit(a);
        (Header{
            .tag = 0x0147,
            .seed = 0,
            .width = epsilon,
            .count = @intCast(keys.len),
        }).put(try out.addManyAsSlice(a, 8));
        var start: usize = 0;
        while (start < keys.len) {
            var low: Slope = .{};
            var high: Slope = .{ .dy = math.maxInt(u32) };
            var i = start + 1;
            while (i < keys.len) : (i += 1) {
                if (keys[i] <= keys[i - 1]) return error.Unsorted;
                const dx = keys[i] - keys[start];
                const rank: u32 = @intCast(i - start);
                const l = Slope{ .dy = rank -| epsilon, .dx = dx };
                const h = Slope{ .dy = rank + epsilon, .dx = dx };
                if (h.less(low) or high.less(l)) break;
                if (low.less(l)) low = l;
                if (h.less(high)) high = h;
            }
            const b = try out.addManyAsSlice(a, stride);
            write(b, keys[start]);
            write(b[8..], low.dx);
            write(b[16..], low.dy);
            write(b[20..], @as(u32, @intCast(start)));
            start = i;
        }
        return out.toOwnedSlice(a);
    }

    pub fn load(bytes: []const u8) !RePgm {
        const h = try Header.parse(bytes, 0x0147);
        if (h.seed != 0 or bytes.len == 8 or (bytes.len - 8) % stride != 0) return error.InvalidIndex;
        var last: u64 = 0;
        var rank: u32 = 0;
        for (0..(bytes.len - 8) / stride) |i| {
            const b = bytes[8 + i * stride ..];
            const x = read(u64, b);
            const y = read(u32, b[20..]);
            if (read(u64, b[8..]) == 0 or y >= h.count or (if (i == 0) y != 0 else x <= last or y <= rank)) {
                return error.InvalidIndex;
            }
            last = x;
            rank = y;
        }
        return .{ .bytes = bytes, .n = h.count, .epsilon = h.width };
    }

    pub fn segments(self: RePgm) usize {
        return (self.bytes.len - 8) / stride;
    }

    pub fn lookup(self: RePgm, keys: []const u64, key: u64) ?usize {
        if (keys.len != self.n or key < read(u64, self.bytes[8..])) return null;
        var lo: usize = 0;
        var hi = self.segments();
        while (hi - lo > 1) {
            const mid = (lo + hi) / 2;
            if (read(u64, self.bytes[8 + mid * stride ..]) <= key) lo = mid else hi = mid;
        }
        const b = self.bytes[8 + lo * stride ..];
        const delta = @as(u128, key - read(u64, b)) * read(u32, b[16..]);
        const predicted: usize = @intCast(@min(self.n - 1, read(u32, b[20..]) + delta / read(u64, b[8..])));
        lo = predicted -| self.epsilon;
        hi = @min(self.n, predicted + self.epsilon + 1);
        while (lo < hi) {
            const mid = (lo + hi) / 2;
            if (keys[mid] == key) return mid;
            if (keys[mid] < key) lo = mid + 1 else hi = mid;
        }
        return null;
    }
};

const count = 10_000;

fn now() i96 {
    return std.Io.Clock.Timestamp.now(t.io, .boot).raw.nanoseconds;
}

fn report(name: []const u8, start: i96, len: usize) void {
    const ns: f64 = @floatFromInt(now() - start);
    const bits: f64 = @floatFromInt(len * 8);
    std.debug.print("[compact_index] {s} {d:.4} bits/key {d:.2} ns/query\n", .{ name, bits / count, ns / count });
}

test "compact_index Ribbon fingerprints" {
    var keys: [count]u64 = undefined;
    for (&keys, 0..) |*key, i| key.* = mix(i);
    inline for (.{ u8, u16 }) |F| {
        const Filter = RibbonFilter(F);
        const bytes = try Filter.build(t.allocator, &keys);
        defer t.allocator.free(bytes);
        const filter = try Filter.load(bytes);
        try t.expect(filter.bytes.ptr == bytes.ptr);
        try t.expectError(error.InvalidIndex, Filter.load(bytes[0 .. bytes.len - 1]));
        const start = now();
        var hits: usize = 0;
        for (keys) |key| hits += @intFromBool(filter.contains(key));
        report("Ribbon " ++ @typeName(F), start, bytes.len);
        try t.expectEqual(count, hits);
        var fp: usize = 0;
        for (count..count + 100_000) |i| fp += @intFromBool(filter.contains(mix(i)));
        std.debug.print("FP {d}/100000\n", .{fp});
        try t.expect(fp < (if (F == u8) 1000 else 10));
    }
}

test "compact_index PtrHash exact permutation" {
    var keys: [count]u64 = undefined;
    for (&keys, 0..) |*key, i| key.* = mix(i);
    const bytes = try PtrHash.build(t.allocator, &keys);
    defer t.allocator.free(bytes);
    const index = try PtrHash.load(bytes);
    try t.expect(bytes.len * 8 < count * 4);
    try t.expectError(error.InvalidIndex, PtrHash.load(bytes[0 .. bytes.len - 1]));
    var seen: [count]bool = @splat(false);
    var output: [count]usize = undefined;
    const start = now();
    for (keys, &output) |key, *pos| pos.* = index.lookup(key);
    report("PtrHash", start, bytes.len);
    for (output) |pos| {
        try t.expect(pos < count and !seen[pos]);
        seen[pos] = true;
    }
}

test "compact_index RePgm nonuniform ranks and gaps" {
    var keys: [count]u64 = undefined;
    for (&keys, 0..) |*key, i| key.* = mix(i);
    std.mem.sort(u64, &keys, {}, std.sort.asc(u64));
    const bytes = try RePgm.build(t.allocator, &keys, 32);
    defer t.allocator.free(bytes);
    const index = try RePgm.load(bytes);
    try t.expectError(error.InvalidIndex, RePgm.load(bytes[0 .. bytes.len - 1]));
    try t.expect(bytes.len < 1000);
    var output: [count]?usize = undefined;
    const start = now();
    for (keys, &output) |key, *pos| pos.* = index.lookup(&keys, key);
    report("RePgm", start, bytes.len);
    std.debug.print("{d} segments\n", .{index.segments()});
    for (output, 0..) |pos, i| try t.expectEqual(@as(?usize, i), pos);
    try t.expect(index.lookup(&keys, keys[0] + 1) == null);
}

test "compact_index deterministic unaligned images and boundary keys" {
    const keys = [_]u64{ 0, 1, 2, 3, 400, 401, 402, math.maxInt(u64) };
    inline for (.{ RibbonFilter(u8), PtrHash, RePgm }) |Index| {
        const args = if (Index == RePgm) .{ t.allocator, &keys, @as(u8, 0) } else .{ t.allocator, &keys };
        const a = try @call(.auto, Index.build, args);
        defer t.allocator.free(a);
        const b = try @call(.auto, Index.build, args);
        defer t.allocator.free(b);
        try t.expectEqualSlices(u8, a, b);
        var storage: [256]u8 align(8) = undefined;
        const image = storage[1..][0..a.len];
        @memcpy(image, a);
        const view = try Index.load(image);
        try t.expect(view.bytes.ptr == image.ptr);
        var seen: [keys.len]bool = @splat(false);
        for (keys, 0..) |key, i| {
            if (Index == RePgm) try t.expectEqual(@as(?usize, i), view.lookup(&keys, key)) else if (Index == PtrHash) {
                const pos = view.lookup(key);
                try t.expect(!seen[pos]);
                seen[pos] = true;
            } else try t.expect(view.contains(key));
        }
    }
    try t.expectError(error.Unsorted, RePgm.build(t.allocator, &.{ 1, 1 }, 1));
    try t.expectError(error.PlacementFailed, PtrHash.build(t.allocator, &.{ 1, 1 }));
}
