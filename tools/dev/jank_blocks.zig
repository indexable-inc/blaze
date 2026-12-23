//! Exact runs of already normalized tokens. Identifier numbering is function-local,
//! so an extra binding before a copy can hide it. Prefer one lead over all pairs:
//! a common seed's first owner can mask other copies, and right-hand hits don't overlap.
const std = @import("std");
const k = 12;
const minimum = 60;
const width = minimum - k + 1;

pub const Block = struct {
    left: usize,
    right: usize,
    x: usize,
    y: usize,
    len: usize,

    fn before(_: void, a: Block, b: Block) bool {
        if (a.len != b.len) return a.len > b.len;
        if (a.left != b.left) return a.left < b.left;
        if (a.right != b.right) return a.right < b.right;
        if (a.x != b.x) return a.x < b.x;
        return a.y < b.y;
    }
};

const Seed = struct { hash: u64, pos: usize };
const Owner = struct { id: usize, pos: usize };

// Number of full windows containing this position. Break ties by earliest offset.
fn context(pos: usize, n: usize) usize {
    return @min(pos, width - 1) + 1 - (pos -| (n - minimum));
}

// Every 60-token run contains a full window. Equal minima evict the older
// position, so each shingle enters and leaves the deque at most once.
const Window = struct {
    queue: [width]Seed = undefined,
    head: usize = 0,
    tail: usize = 0,
    last: ?usize = null,

    fn push(w: *Window, pos: usize, hash: u64) ?Seed {
        if (w.head < w.tail and pos - w.queue[w.head % width].pos >= width) w.head += 1;
        while (w.head < w.tail and w.queue[(w.tail - 1) % width].hash >= hash) w.tail -= 1;
        w.queue[w.tail % width] = .{ .hash = hash, .pos = pos };
        w.tail += 1;
        if (pos + 1 < width) return null;
        const seed = w.queue[w.head % width];
        if (w.last == seed.pos) return null;
        w.last = seed.pos;
        return seed;
    }
};

pub fn blocks(a: std.mem.Allocator, sequences: []const []const u64) ![]const Block {
    var owners: std.AutoHashMapUnmanaged(u64, Owner) = .empty;
    defer owners.deinit(a);
    var found: std.ArrayList(Block) = .empty;
    errdefer found.deinit(a);
    for (sequences, 0..) |tokens, right| {
        if (tokens.len < minimum) continue;
        var w: Window = .{};
        var covered: usize = 0;
        for (0..tokens.len - k + 1) |pos| {
            var bytes: [8 * k]u8 = undefined;
            for (tokens[pos..][0..k], 0..) |word, j| std.mem.writeInt(u64, bytes[8 * j ..][0..8], word, .little);
            const seed = w.push(pos, std.hash.Wyhash.hash(0, &bytes)) orelse continue;
            const slot = try owners.getOrPut(a, seed.hash);
            const owner = slot.value_ptr;
            if (!slot.found_existing) {
                owner.* = .{ .id = right, .pos = seed.pos };
                continue;
            }
            if (owner.id == right) {
                if (context(seed.pos, tokens.len) > context(owner.pos, tokens.len)) owner.pos = seed.pos;
                continue;
            }
            if (seed.pos < covered) continue;
            const left = sequences[owner.id];
            var x = owner.pos;
            var y = seed.pos;
            if (!std.mem.eql(u64, left[x..][0..k], tokens[y..][0..k])) continue;
            while (x > 0 and y > covered and left[x - 1] == tokens[y - 1]) {
                x -= 1;
                y -= 1;
            }
            var len = seed.pos - y + k;
            while (x + len < left.len and y + len < tokens.len and left[x + len] == tokens[y + len]) len += 1;
            if (len < minimum) continue;
            // Failed extensions cost < minimum comparisons. Successful ones
            // consume this interval, even on long runs of a single token.
            covered = y + len;
            try found.append(a, .{ .left = owner.id, .right = right, .x = x, .y = y, .len = len });
        }
    }
    std.mem.sortUnstable(Block, found.items, {}, Block.before);
    return found.toOwnedSlice(a);
}

test "rightmost tied minimum, once per position" {
    var w: Window = .{};
    for (0..48) |i| try std.testing.expect(w.push(i, 1) == null);
    try std.testing.expectEqual(48, w.push(48, 1).?.pos);
    try std.testing.expect(w.push(49, 2) == null);
    try std.testing.expectEqual(50, w.push(50, 1).?.pos);
}

test "a shared seed alone is insufficient" {
    const a = std.testing.allocator;
    var left: [60]u64 = undefined;
    for (&left, 0..) |*word, i| word.* = i;
    var right = left;
    right[0] += 1;
    const hits = try blocks(a, &.{ &left, &right });
    defer a.free(hits);
    try std.testing.expectEqual(0, hits.len);
}

test "unrelated surrounding tokens, exact cutoff and longest first" {
    const a = std.testing.allocator;
    var left: [256]u64 = undefined;
    for (&left, 0..) |*word, i| word.* = i;
    var right: [300]u64 = @splat(999);
    @memcpy(right[3..63], left[110..170]);
    @memcpy(right[94..180], left[9..95]);
    @memcpy(right[200..259], left[175..234]);
    const hits = try blocks(a, &.{ &left, &right, left[0..59] });
    defer a.free(hits);
    try std.testing.expectEqualSlices(Block, &.{
        .{ .left = 0, .right = 1, .x = 9, .y = 94, .len = 86 },
        .{ .left = 0, .right = 1, .x = 110, .y = 3, .len = 60 },
    }, hits);
}

test "repeated boilerplate produces one lead per later function" {
    const a = std.testing.allocator;
    const body: [8192]u64 = @splat(1);
    const hits = try blocks(a, &.{ &body, &body, &body });
    defer a.free(hits);
    try std.testing.expectEqualSlices(Block, &.{
        .{ .left = 0, .right = 1, .x = 0, .y = 0, .len = body.len },
        .{ .left = 0, .right = 2, .x = 0, .y = 0, .len = body.len },
    }, hits);
}
