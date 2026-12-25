//! Near duplicates among distinct function bodies, by sets of five-token shingles.
const std = @import("std");
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const mem = std.mem;
const testing = std.testing;
const none = std.math.maxInt(usize);

pub const Pair = struct {
    left: usize,
    right: usize,
    percent: usize,

    fn before(_: void, x: Pair, y: Pair) bool {
        return if (x.left == y.left) x.right < y.right else x.left < y.left;
    }
};

const Set = struct {
    id: usize,
    start: usize,
    len: usize,
    seen: usize = none,

    fn shorter(_: void, x: Set, y: Set) bool {
        return if (x.len == y.len) x.id < y.id else x.len < y.len;
    }
};

const Posting = struct { set: usize, pos: usize, next: usize };

fn shingles(out: []u64, tokens: []const u64) usize {
    for (out, 0..) |*hash, i| {
        var bytes: [40]u8 = undefined;
        // jank_functions numbers identifiers by first use in the body. An inserted
        // declaration renumbers later identifiers, but not their local equalities.
        const window = tokens[i..][0..5];
        for (window, 0..) |word, j| {
            const local: u64 = if (word < 1 << 32) mem.findScalar(u64, window[0..j], word) orelse j else word;
            mem.writeInt(u64, bytes[j * 8 ..][0..8], local, .little);
        }
        hash.* = std.hash.Wyhash.hash(0, &bytes);
    }
    mem.sortUnstable(u64, out, {}, std.sort.asc(u64));
    var n: usize = 0;
    for (out) |hash| {
        if (n != 0 and out[n - 1] == hash) continue;
        out[n] = hash;
        n += 1;
    }
    return n;
}

// The first shared prefix hit is the smallest common hash. No skipped
// position can contribute to the intersection. 10 I >= 7 (L + R - I).
fn percent(x: []const u64, y: []const u64, first_x: usize, first_y: usize) ?usize {
    const total = x.len + y.len;
    const need = (7 * total + 16) / 17;
    var i = first_x + 1;
    var j = first_y + 1;
    var common: usize = 1;
    while (i < x.len and j < y.len) {
        if (common + @min(x.len - i, y.len - j) < need) return null;
        if (x[i] == y[j]) {
            common += 1;
            i += 1;
            j += 1;
        } else if (x[i] < y[j]) {
            i += 1;
        } else {
            j += 1;
        }
    }
    if (common < need) return null;
    return @intCast(@as(u128, common) * 100 / (total - common));
}

// Rare shingles first keeps shared boilerplate out of the prefix index.
// All sets must use the same total order. Low bits break frequency ties
// without merging distinct hashes, preserving the exact Jaccard join.
fn rareFirst(a: A, hashes: []u64, sets: []const Set) !void {
    var ranks: std.AutoHashMapUnmanaged(u64, u64) = .empty;
    defer ranks.deinit(a);
    for (hashes) |hash| {
        const entry = try ranks.getOrPut(a, hash);
        if (!entry.found_existing) entry.value_ptr.* = ranks.count();
        entry.value_ptr.* = try std.math.add(u64, entry.value_ptr.*, 1 << 32);
    }
    for (sets) |set| {
        const keys = hashes[set.start..][0..set.len];
        for (keys) |*key| key.* = ranks.get(key.*).?;
        mem.sortUnstable(u64, keys, {}, std.sort.asc(u64));
    }
}

/// Returns pairs in input index order. The caller owns the slice.
pub fn pairs(a: A, sequences: []const []const u64) ![]Pair {
    var hashes: ArrayList(u64) = .empty;
    defer hashes.deinit(a);
    var sets: ArrayList(Set) = .empty;
    defer sets.deinit(a);
    for (sequences, 0..) |tokens, id| {
        if (tokens.len < 36) continue;
        const start = hashes.items.len;
        const len = shingles(try hashes.addManyAsSlice(a, tokens.len - 4), tokens);
        if (len < 32) {
            hashes.shrinkRetainingCapacity(start);
            continue;
        }
        hashes.shrinkRetainingCapacity(start + len);
        try sets.append(a, .{ .id = id, .start = start, .len = len });
    }
    try rareFirst(a, hashes.items, sets.items);
    mem.sortUnstable(Set, sets.items, {}, Set.shorter);

    var heads: std.AutoHashMapUnmanaged(u64, usize) = .empty;
    defer heads.deinit(a);
    var postings: ArrayList(Posting) = .empty;
    defer postings.deinit(a);
    var found: ArrayList(Pair) = .empty;
    errdefer found.deinit(a);
    for (sets.items, 0..) |cur, row| {
        const x = hashes.items[cur.start..][0..cur.len];
        // A match contains at least ceil(0.7 n) hashes from each set.
        // Its first common hash must therefore lie in both prefixes.
        const omit = 3 * x.len / 10;
        for (x[0 .. omit + 1], 0..) |hash, pos| {
            const head = try heads.getOrPut(a, hash);
            const first = if (head.found_existing) head.value_ptr.* else none;
            var at = first;
            while (at != none) {
                const hit = postings.items[at];
                at = hit.next;
                const prev = &sets.items[hit.set];
                // Newest postings first, so all remaining sets are at least as short.
                if (prev.len < x.len - omit) break;
                if (prev.seen == row) continue;
                prev.seen = row;
                const y = hashes.items[prev.start..][0..prev.len];
                const score = percent(x, y, pos, hit.pos) orelse continue;
                try found.append(a, .{
                    .left = @min(cur.id, prev.id),
                    .right = @max(cur.id, prev.id),
                    .percent = score,
                });
            }
            head.value_ptr.* = postings.items.len;
            try postings.append(a, .{ .set = row, .pos = pos, .next = first });
        }
    }
    mem.sortUnstable(Pair, found.items, {}, Pair.before);
    return found.toOwnedSlice(a);
}

const literal: u64 = 1 << 63;

test "near pairs include exactly 70 percent once and reject a one-token larger shift" {
    const a = testing.allocator;
    var t: [105]u64 = undefined;
    for (&t, 0..) |*v, i| v.* = literal | i;
    const result = try pairs(a, &.{ t[0..89], t[15..104], t[16..105] });
    defer a.free(result);
    // 85 distinct shingles each. Overlaps of 70/100, 69/101 and 84/86.
    try testing.expectEqualSlices(Pair, &.{
        .{ .left = 0, .right = 1, .percent = 70 },
        .{ .left = 1, .right = 2, .percent = 97 },
    }, result);
}

test "near pairs ignore boilerplate and count a repeated shingle once" {
    const a = testing.allocator;
    var t: [144]u64 = undefined;
    for (&t, 0..) |*v, i| v.* = literal | (i % 32);
    var repeated: [144]u64 = undefined;
    for (&repeated, 0..) |*v, i| v.* = literal | (i % 31);
    const result = try pairs(a, &.{ &repeated, &t, repeated[0..90], t[0..80] });
    defer a.free(result);
    try testing.expectEqualSlices(Pair, &.{.{ .left = 1, .right = 3, .percent = 100 }}, result);
}

test "near pairs length cutoff is inclusive and preserves input indices" {
    const a = testing.allocator;
    var t: [144]u64 = undefined;
    for (&t, 0..) |*v, i| v.* = literal | i;
    const result = try pairs(a, &.{ &t, t[0..101], t[0..102] });
    defer a.free(result);
    try testing.expectEqualSlices(Pair, &.{
        .{ .left = 0, .right = 2, .percent = 70 },
        .{ .left = 1, .right = 2, .percent = 98 },
    }, result);
}

test "near pairs preserve repeated identifiers after a new first use" {
    const a = testing.allocator;
    var original: [100]u64 = undefined;
    var inserted: [101]u64 = undefined;
    var distinct: [100]u64 = undefined;
    inserted[0] = 1;
    for (&original, 0..) |*v, i| {
        const id = i / 4 + 1;
        v.* = if (i % 2 == 0) id else literal | i;
        inserted[i + 1] = if (i % 2 == 0) id + 1 else v.*;
        distinct[i] = if (i % 2 == 0) i / 2 + 1 else v.*;
    }
    const result = try pairs(a, &.{ &original, &inserted, &distinct });
    defer a.free(result);
    try testing.expectEqualSlices(Pair, &.{.{ .left = 0, .right = 1, .percent = 98 }}, result);
}

test "near pairs agree with exhaustive Jaccard across lengths, edits and repetitions" {
    const a = testing.allocator;
    var bodies: [32][140]u64 = undefined;
    var sequences: [bodies.len][]const u64 = undefined;
    var scratch: [bodies.len][136]u64 = undefined;
    var sets: [bodies.len][]const u64 = undefined;
    for (&bodies, 0..) |*body, row| {
        const family = row % 4;
        const edits = row / 4;
        for (body, 0..) |*v, i| {
            const pos = if (family == 3) i % 17 else i;
            v.* = if (pos % 3 == 0) pos / 6 + row + 1 else literal | (family * 200 + pos);
        }
        for (0..edits) |k| body[(k * 23 + row) % 80] = literal | (1000 + k);
        sequences[row] = body[0 .. 80 + (row * 37) % 61];
        const n = shingles(scratch[row][0 .. sequences[row].len - 4], sequences[row]);
        sets[row] = scratch[row][0..n];
    }
    const actual = try pairs(a, &sequences);
    defer a.free(actual);
    var matches: usize = 0;
    for (sets, 0..) |x, left| {
        if (x.len < 32) continue;
        for (sets[left + 1 ..], left + 1..) |y, right| {
            if (y.len < 32) continue;
            var shared: usize = 0;
            for (x) |h| shared += @intFromBool(mem.findScalar(u64, y, h) != null);
            const score = 100 * shared / (x.len + y.len - shared);
            if (score < 70) continue;
            try testing.expect(matches < actual.len);
            try testing.expectEqual(Pair{ .left = left, .right = right, .percent = score }, actual[matches]);
            matches += 1;
        }
    }
    try testing.expect(matches > 0);
    try testing.expectEqual(matches, actual.len);
}
