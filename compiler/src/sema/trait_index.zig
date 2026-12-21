//! Sorted discrimination paths with a first-hit accelerator.
//! Include the importing suites for lazy test discovery. Run zig build test -Dfilter="resolve: nested tests" -Dfilter="registry BZDH maps" -Dfilter=trait_index -Dfilter=BZTR01
const std = @import("std");
const frontier = @import("../l1_frontier.zig");
const A = std.mem.Allocator;
const SymId = @import("../cas.zig").SymId;
const ItemId = u32;
const none = std.math.maxInt(u32);

pub const Domain = enum(u3) { symbol, nominal, builtin, ref, nominal_const, builtin_const };

pub const ConcreteKey = u64;
const wide: u64 = 1 << 63;

fn mix(x: u64) u64 {
    const y = (x ^ (x >> 30)) *% 0xbf58476d1ce4e5b9;
    const z = (y ^ (y >> 27)) *% 0x94d049bb133111eb;
    return z ^ (z >> 31);
}

pub const FlatMethodEntry = extern struct {
    trait: SymId,
    owner: u32,
    method: SymId,
    item: ItemId,

    fn less(_: void, a: FlatMethodEntry, b: FlatMethodEntry) bool {
        if (a.trait != b.trait) return a.trait.index() < b.trait.index();
        if (a.owner != b.owner) return a.owner < b.owner;
        return a.method.index() < b.method.index();
    }

    fn same(a: FlatMethodEntry, b: FlatMethodEntry) bool {
        return a.trait == b.trait and a.owner == b.owner and a.method == b.method;
    }
    // Full-width triples need a leaf equality check on fingerprint hits.

    fn key(e: FlatMethodEntry, domain: Domain) ConcreteKey {
        const trait_id: u64 = e.trait.index();
        const m: u64 = e.method.index();
        const d: u64 = @backingInt(domain);
        if ((trait_id | e.owner | m) >> 20 == 0) return (d << 60) | (trait_id << 40) | (@as(u64, e.owner) << 20) | m;
        return wide | (d << 60) | ((mix((trait_id << 32) | e.owner) ^ mix(m)) & ((wide >> 3) - 1));
    }
};

const Slot = extern struct { key: u64 = 0, end: u32 = 0, leaf: u32 = none };
comptime {
    if (@sizeOf(Slot) != 16 or @sizeOf(FlatMethodEntry) != 16) @compileError("eight entries per line");
}

pub const Head = enum(u4) { any, ref, mut_ref, slice, vec, option, result, tuple, array, fn_ptr, nominal, ptr };

fn tag(id: SymId, base: u6) u64 {
    if (id == .empty) return 0;
    const h = mix(id.index());
    return (@as(u64, 1) << (base + @as(u6, @intCast(h % 26)))) | (@as(u64, 1) << (base + @as(u6, @intCast((h >> 32) % 26))));
}

pub fn signature(trait: SymId, kind: Head, nominal: SymId) u64 {
    const constructor = if (kind == .any) 0 else @as(u64, 1) << @backingInt(kind);
    return constructor | tag(trait, 12) | tag(nominal, 38);
}

/// Borrowed by lowering clones. Both slices belong to the frozen index.
pub const BuiltinMethods = struct {
    slots: []const Slot = &.{},
    rows: []const FlatMethodEntry = &.{},

    pub fn get(self: BuiltinMethods, key: struct { owner: SymId, trait_name: SymId, method: SymId }) ?ItemId {
        return TraitIndex.probe(self.slots, self.rows, .builtin, key.trait_name, key.owner.index(), key.method);
    }
};

pub const MethodGoal = struct { receiver: u32, trait: SymId, method: SymId };
/// Distinct parameters may instantiate to the same TypeId but have
/// different bounds. A declaration identifies the parameter's binder.
pub const BoundGoal = struct { declaration: ItemId, parameter: SymId, receiver: u32, method: SymId };
pub const TraitIndex = struct {
    tables: std.EnumArray(Domain, std.ArrayList(FlatMethodEntry)) = .initFill(.empty),
    slots: []align(128) Slot = &.{},
    masks: std.array_list.Aligned(u64, .@"16") = .empty,
    blankets: std.ArrayList(u32) = .empty,
    supers: SupertraitMatrix = .{},

    pub fn deinit(self: *TraitIndex, a: A) void {
        for (&self.tables.values) |*table| table.deinit(a);
        a.free(self.slots);
        self.masks.deinit(a);
        self.blankets.deinit(a);
        self.* = .{};
    }

    pub fn add(self: *TraitIndex, a: A, domain: Domain, trait: SymId, owner: u32, method: SymId, item: ItemId) !void {
        try self.tables.getPtr(domain).append(a, .{ .trait = trait, .owner = owner, .method = method, .item = item });
    }

    pub fn addBlanket(self: *TraitIndex, a: A, impl_index: u32, mask: u64) !void {
        try self.masks.ensureUnusedCapacity(a, 1);
        try self.blankets.append(a, impl_index);
        self.masks.appendAssumeCapacity(mask);
    }

    pub fn finish(self: *TraitIndex, a: A) !void {
        self.supers.close();
        var count: usize = 0;
        for (self.tables.values) |table| count += table.items.len;
        if (count == 0) return;
        const len = try std.math.ceilPowerOfTwo(usize, @max(8, count * 2));
        self.slots = try a.alignedAlloc(Slot, .fromByteUnits(128), len);
        @memset(self.slots, .{});
        for (self.tables.values, 0..) |table, d| {
            const rows = table.items;
            std.mem.sort(FlatMethodEntry, rows, {}, FlatMethodEntry.less);
            const domain: Domain = @fromBackingInt(@as(u3, @intCast(d)));
            for (rows, 0..) |row, leaf| {
                if (leaf > 0 and row.same(rows[leaf - 1])) continue;
                var end = leaf + 1;
                while (end < rows.len and row.same(rows[end])) end += 1;
                const key = row.key(domain);
                const home = mix(key) & (len - 1);
                var offset: usize = 0;
                while (self.slots[home ^ offset].leaf != none) offset += 1;
                self.slots[home ^ offset] = .{ .key = key, .end = @intCast(end), .leaf = @intCast(leaf) };
            }
        }
    }

    pub fn builtinMethods(self: *const TraitIndex) BuiltinMethods {
        return .{ .slots = self.slots, .rows = self.tables.get(.builtin).items };
    }

    pub fn get(self: *const TraitIndex, domain: Domain, trait: SymId, owner: u32, method: SymId) ?ItemId {
        return probe(self.slots, self.tables.get(domain).items, domain, trait, owner, method);
    }

    fn probe(slots: []const Slot, rows: []const FlatMethodEntry, domain: Domain, trait: SymId, owner: u32, method: SymId) ?ItemId {
        if (slots.len == 0) return null;
        const row = FlatMethodEntry{ .trait = trait, .owner = owner, .method = method, .item = 0 };
        const key = row.key(domain);
        const matches = probeAt(slots, rows, row, key, mix(key) & (slots.len - 1));
        if (matches.len == 0) return null;
        // Qualified builtin dispatch prefers the last declaration.
        return matches[if (domain == .builtin and trait != .empty and method != .empty) matches.len - 1 else 0].item;
    }

    pub fn overloads(self: *const TraitIndex, domain: Domain, trait: SymId, owner: u32, method: SymId) []const FlatMethodEntry {
        if (self.slots.len == 0) return &.{};
        const row = FlatMethodEntry{ .trait = trait, .owner = owner, .method = method, .item = 0 };
        const key = row.key(domain);
        return probeAt(self.slots, self.tables.get(domain).items, row, key, mix(key) & (self.slots.len - 1));
    }

    inline fn probeAt(slots: []const Slot, rows: []const FlatMethodEntry, row: FlatMethodEntry, key: ConcreteKey, home: usize) []const FlatMethodEntry {
        // XOR enumerates all eight lanes of the home line before spilling.
        var offset: usize = 0;
        while (true) : (offset += 1) {
            const s = slots[home ^ offset];
            if (s.leaf == none) break;
            if (s.key == key and (key & wide == 0 or rows[s.leaf].same(row))) return rows[s.leaf..s.end];
        }
        return &.{};
    }

    pub fn lookup(self: *const TraitIndex, trait: SymId, head: SymId, method: SymId) ?ItemId {
        return self.get(.symbol, trait, head.index(), method);
    }

    pub const Query = struct {
        trait: SymId,
        head: SymId,
        method: SymId,

        fn row(q: Query) FlatMethodEntry {
            return .{ .trait = q.trait, .owner = q.head.index(), .method = q.method, .item = 0 };
        }
    };

    /// Issue all independent reads before the first dependent probe. Keep
    /// the original triples for wide-key fingerprint collision checks.
    pub fn lookupBatch8(self: *const TraitIndex, queries: *const [8]Query) [8]?ItemId {
        const slots = self.slots;
        if (slots.len == 0) return @splat(null);
        var keys: [8]ConcreteKey = undefined;
        var homes: [8]usize = undefined;
        inline for (0..8) |i| {
            keys[i] = queries[i].row().key(.symbol);
            homes[i] = mix(keys[i]) & (slots.len - 1);
            frontier.prefetchRead(&slots[homes[i]]);
        }
        const rows = self.tables.get(.symbol).items;
        var results: [8]?ItemId = undefined;
        inline for (0..8) |i| {
            const matches = probeAt(slots, rows, queries[i].row(), keys[i], homes[i]);
            results[i] = if (matches.len == 0) null else matches[0].item;
        }
        return results;
    }

    /// Caller supplies one output slot per blanket. Preserve source order.
    pub fn filterBlankets(self: *const TraitIndex, query_mask: u64, out_indices: []u32) []u32 {
        const masks = self.masks.items;
        std.debug.assert(out_indices.len >= masks.len);
        const V = @Vector(2, u64);
        const q: V = @splat(query_mask);
        var i: usize = 0;
        var n: usize = 0;
        while (i + 8 <= masks.len) : (i += 8) {
            const line = frontier.APPLE_CACHE_LINE_BYTES / @sizeOf(u64);
            if (i % line == 0 and i + 2 * line < masks.len) frontier.prefetchRead(&masks[i + 2 * line]);
            var bits: u8 = 0;
            inline for (0..4) |j| {
                const m: V = masks[i + j * 2 ..][0..2].*;
                const pair: u2 = @bitCast((q & m) == m);
                bits |= @as(u8, pair) << (j * 2);
            }
            while (bits != 0) : (bits &= bits - 1) {
                out_indices[n] = self.blankets.items[i + @as(usize, @ctz(bits))];
                n += 1;
            }
        }
        while (i < masks.len) : (i += 1) {
            if (query_mask & masks[i] != masks[i]) continue;
            out_indices[n] = self.blankets.items[i];
            n += 1;
        }
        return out_indices[0..n];
    }
};

pub const SupertraitMatrix = struct {
    ids: [128]ItemId = @splat(none),
    rows: [128]u128 = @splat(0),
    len: u8 = 0,

    fn bit(i: u7) u128 {
        return @as(u128, 1) << i;
    }

    pub fn dense(self: *const SupertraitMatrix, id: ItemId) ?u7 {
        for (self.ids[0..self.len], 0..) |item, i| if (item == id) return @intCast(i);
        return null;
    }

    pub fn include(self: *SupertraitMatrix, id: ItemId) ?u7 {
        if (self.dense(id)) |i| return i;
        if (self.len == 128) return null;
        const i: u7 = @intCast(self.len);
        self.len += 1;
        self.ids[i] = id;
        self.rows[i] = bit(i);
        return i;
    }

    pub fn edge(self: *SupertraitMatrix, sub: ItemId, super: ItemId) void {
        const i = self.include(sub) orelse return;
        const k = self.include(super) orelse return;
        self.rows[i] |= bit(k);
    }

    pub fn close(self: *SupertraitMatrix) void {
        if (self.len == 128 and @import("../accel/sme2_512bit.zig").closure128Sme2(&self.rows)) return;
        self.closeScalar();
    }

    pub fn closeScalar(self: *SupertraitMatrix) void {
        const rows = self.rows[0..self.len];
        for (0..rows.len) |k| {
            const pivot = rows[k];
            for (rows) |*row| {
                if (row.* & bit(@intCast(k)) != 0) row.* |= pivot;
            }
        }
    }

    pub inline fn implies(self: *const SupertraitMatrix, sub: u7, super: u7) bool {
        return self.rows[sub] & bit(super) != 0;
    }
};

pub const GoalId = u64;
/// Prefix traversal of a type. Emit constructor arity to distinguish trees
/// and count binders from the innermost scope, independent of spelling.
pub const Shape = struct {
    hash: u64 = 0,

    pub fn constructor(self: *Shape, symbol: SymId, arity: u16) void {
        self.hash = mix(self.hash ^ (1 << 62) ^ (@as(u64, symbol.index()) << 16) ^ arity);
    }

    pub fn bound(self: *Shape, depth: u32, level: u32, position: u16) error{Unbound}!void {
        if (level >= depth) return error.Unbound;
        self.hash = mix(self.hash ^ wide ^ (@as(u64, depth - level - 1) << 16) ^ position);
    }
};

pub const Goal = struct {
    trait: SymId,
    self_shape_hash: u64,
    arg_shape_hash: u64,

    pub fn id(g: Goal) GoalId {
        return mix(mix(mix(g.trait.index()) ^ g.self_shape_hash) ^ g.arg_shape_hash);
    }
};

/// Session-local. A full table evicts the home slot. No deletion holes.
/// Only a completed search may publish a negative answer.
pub const GoalCache = struct {
    const Entry = struct { goal: Goal, answer: Answer };
    pub const Answer = union(enum) { found: ItemId, exhausted };
    entries: [256]?Entry = @splat(null),
    hits: u64 = 0,
    misses: u64 = 0,

    fn probe(self: *GoalCache, g: Goal) *?Entry {
        const home: u8 = @truncate(g.id());
        var i = home;
        for (0..8) |_| {
            const e = self.entries[i] orelse return &self.entries[i];
            if (std.meta.eql(e.goal, g)) return &self.entries[i];
            i +%= 1;
        }
        return &self.entries[home];
    }

    pub fn put(self: *GoalCache, g: Goal, answer: Answer) void {
        self.probe(g).* = .{ .goal = g, .answer = answer };
    }

    pub fn get(self: *GoalCache, g: Goal) ?Answer {
        if (self.probe(g).*) |e| {
            if (std.meta.eql(e.goal, g)) {
                self.hits += 1;
                return e.answer;
            }
        }
        self.misses += 1;
        return null;
    }
};
fn sym(i: u32) SymId {
    return @fromBackingInt(i);
}
const t = std.testing;

test "trait_index canonical goals ignore binder names and ambient depth" {
    var x: Shape = .{};
    var y: Shape = .{};
    try x.bound(2, 0, 1);
    try y.bound(9, 7, 1);
    try t.expectEqual(x.hash, y.hash);
    try t.expectError(error.Unbound, y.bound(2, 2, 0));
    var cache: GoalCache = .{};
    var goal = Goal{ .trait = sym(1), .self_shape_hash = x.hash, .arg_shape_hash = y.hash };
    try t.expect(cache.get(goal) == null);
    cache.put(goal, .exhausted);
    try t.expect(cache.get(goal).? == .exhausted);
    cache.put(goal, .{ .found = 9 });
    try t.expectEqual(9, cache.get(goal).?.found);
    try t.expectEqual(2, cache.hits);
    for (0..300) |i| {
        goal.arg_shape_hash = i;
        cache.put(goal, .{ .found = @intCast(i) });
        try t.expectEqual(i, cache.get(goal).?.found);
    }
    goal.arg_shape_hash = 301;
    try t.expect(cache.get(goal) == null);
    try t.expectEqual(2, cache.misses);
}

test "trait_index wide keys, precedence, SIMD tail and dense closure" {
    var idx: TraitIndex = .{};
    defer idx.deinit(t.allocator);
    var queries: [8]TraitIndex.Query = undefined;
    for (&queries, [_]u32{ none, 7, 8, 0, 7, none - 1, none, 1 }) |*q, head| q.* = .{ .trait = sym(1), .head = sym(head), .method = sym(3) };
    try t.expectEqual(@as([8]?ItemId, @splat(null)), idx.lookupBatch8(&queries));
    for ([_]u32{ none, 7, none }) |id| try idx.add(t.allocator, .symbol, sym(1), id, sym(3), @intCast(idx.tables.get(.symbol).items.len));
    for ([_]u32{ 41, 42 }) |id| try idx.add(t.allocator, .builtin, sym(1), 7, sym(3), id);
    for (0..19) |i| try idx.addBlanket(t.allocator, @intCast(i), if (i % 3 == 0) 0 else 4);
    for (0..127) |i| idx.supers.edge(@intCast(i), @intCast(i + 1));
    idx.supers.edge(127, 126);
    try t.expectEqual(null, idx.supers.include(128));
    try idx.finish(t.allocator);
    try t.expect(idx.supers.implies(0, 127));
    try t.expect(!idx.supers.implies(127, 0));
    try t.expectEqual(0, idx.lookup(sym(1), sym(none), sym(3)).?);
    try t.expectEqual(1, idx.lookup(sym(1), sym(7), sym(3)).?);
    try t.expectEqual(null, idx.lookup(sym(1), sym(8), sym(3)));
    for (queries, idx.lookupBatch8(&queries)) |q, result| try t.expectEqual(idx.lookup(q.trait, q.head, q.method), result);
    const wide_rows = idx.overloads(.symbol, sym(1), none, sym(3));
    try t.expectEqual(2, wide_rows.len);
    try t.expectEqual(0, wide_rows[0].item);
    try t.expectEqual(2, wide_rows[1].item);
    try t.expectEqual(0, idx.overloads(.builtin, sym(1), none, sym(3)).len);
    try t.expectEqual(2, idx.overloads(.builtin, sym(1), 7, sym(3)).len);
    try t.expectEqual(42, idx.builtinMethods().get(.{ .owner = sym(7), .trait_name = sym(1), .method = sym(3) }).?);
    var out: [19]u32 = undefined;
    try t.expectEqualSlices(u32, &.{ 0, 3, 6, 9, 12, 15, 18 }, idx.filterBlankets(2, &out));
    try t.expectEqual(19, idx.filterBlankets(4, &out).len);
}

fn now() std.Io.Timestamp {
    return std.Io.Clock.awake.now(t.io);
}
fn per(start: std.Io.Timestamp, n: usize) f64 {
    return @as(f64, @floatFromInt(start.durationTo(now()).nanoseconds)) / @as(f64, @floatFromInt(n));
}

test "trait_index silicon lookup and closure" {
    var idx: TraitIndex = .{};
    defer idx.deinit(t.allocator);
    const Row = @import("resolve/mod.zig").TraitImplRow;
    const rows = try t.allocator.alloc(Row, 1000);
    defer t.allocator.free(rows);
    for (rows, 0..) |*row, i| {
        const id: u32 = @intCast(i + 1);
        row.* = .{ .scope = 0, .self_type = sym(1), .trait_name = sym(id), .is_ref_blanket = false, .file_id = 0, .impl_node = id, .next_for_owner = if (i == 999) null else i + 1 };
        try idx.add(t.allocator, .symbol, sym(id), 1, sym(2), id);
        if (i < 256) try idx.addBlanket(t.allocator, id, signature(sym(id), .any, .empty));
    }
    try idx.finish(t.allocator);
    var out: [256]u32 = undefined;
    var total: usize = 0;
    for (1..257) |i| {
        const mask = signature(sym(@intCast(i)), .option, .empty);
        const hits = idx.filterBlankets(mask, &out);
        var count: usize = 0;
        for (idx.masks.items, 1..) |m, id| {
            if (mask & m != m) continue;
            try t.expectEqual(id, hits[count]);
            count += 1;
        }
        try t.expectEqual(count, hits.len);
        total += count;
    }
    const n = 10000;
    var sum: usize = 0;
    var start = now();
    for (0..n * 10) |i| sum += idx.lookup(sym(@intCast(i * 397 % 1000 + 1)), sym(1), sym(2)).?;
    const direct = per(start, n * 10);
    var scan: usize = 0;
    start = now();
    for (0..n) |i| {
        const trait = sym(@intCast(i * 397 % 1000 + 1));
        var cursor: ?usize = 0;
        while (cursor) |j| {
            if (rows[j].trait_name == trait) {
                scan += rows[j].impl_node;
                break;
            }
            cursor = rows[j].next_for_owner;
        }
    }
    const linear = per(start, n);
    try t.expectEqual(sum, scan * 10);
    start = now();
    for (0..n) |i| {
        const hits = idx.filterBlankets(signature(sym(@intCast(i % 256 + 1)), .option, .empty), &out);
        std.mem.doNotOptimizeAway(hits);
    }
    const simd = per(start, n);
    var matrix: SupertraitMatrix = .{};
    for (0..127) |i| matrix.edge(@intCast(i), @intCast(i + 1));
    start = now();
    for (0..100) |_| {
        var copy = matrix;
        copy.close();
        std.mem.doNotOptimizeAway(&copy);
    }
    const closure = per(start, 100);
    const rejected = 100 - 100 * @as(f64, @floatFromInt(total)) / (256 * 256);
    std.debug.print("\nTrait index: {d:.2} ns/lookup, chain {d:.2} ns/lookup, 256 blankets {d:.2}% rejected {d:.2} ns/query, 128-trait closure {d:.2} ns\n", .{ direct, linear, rejected, simd, closure });
}

test "trait_index lookupBatch8 vs scalar" {
    // A 2 MiB slot table exceeds L1. Both paths consume the same permutation.
    const n = 65536;
    var idx: TraitIndex = .{};
    defer idx.deinit(t.allocator);
    const batches = try t.allocator.alloc([8]TraitIndex.Query, n / 8);
    defer t.allocator.free(batches);
    for (batches, 0..) |*batch, b| {
        for (batch, 0..) |*q, j| {
            const id: u32 = @intCast(((b * 8 + j) * 40503) % n + 1);
            q.* = .{ .trait = sym(id), .head = sym(1), .method = sym(2) };
            try idx.add(t.allocator, .symbol, q.trait, 1, q.method, id);
        }
    }
    try idx.finish(t.allocator);
    var scalar: f64 = 0;
    var batched: f64 = 0;
    for (0..4) |round| {
        for (0..2) |pass| {
            var sum: u64 = 0;
            const batch_first = (round + pass) % 2 == 0;
            const start = now();
            if (batch_first) {
                for (batches) |*batch| {
                    for (idx.lookupBatch8(batch)) |result| sum += result.?;
                }
                batched += per(start, n);
            } else {
                for (batches) |*batch| {
                    for (batch) |q| sum += idx.lookup(q.trait, q.head, q.method).?;
                }
                scalar += per(start, n);
            }
            try t.expectEqual(n * (n + 1) / 2, sum);
        }
    }
    std.debug.print("\nTrait index (2 MiB): scalar {d:.2} ns/lookup, batch8 {d:.2} ns/lookup\n", .{ scalar / 4, batched / 4 });
}

// Share the benchmark distribution with the parity tests. XOR permutes
// the topological order so pivots have both higher and lower successors.
pub fn testMatrix(random: std.Random, shape: enum { sparse, dense, cyclic }) SupertraitMatrix {
    var m: SupertraitMatrix = .{ .len = 128 };
    const threshold: u8 = switch (shape) {
        .sparse => 6,
        .dense => 192,
        .cyclic => 4,
    };
    for (&m.rows, 0..) |*row, i| {
        row.* = SupertraitMatrix.bit(@intCast(i));
        for (0..128) |j| {
            if ((shape == .cyclic or (i ^ 85) < (j ^ 85)) and random.int(u8) < threshold)
                row.* |= SupertraitMatrix.bit(@intCast(j));
        }
    }
    return m;
}

test "M5 tile closure matches scalar on sparse and dense DAGs and cycles" {
    var rng = std.Random.DefaultPrng.init(128);
    inline for (.{ .sparse, .dense, .cyclic }) |shape| {
        for (0..16) |_| {
            var m = testMatrix(rng.random(), shape);
            var ref = m;
            ref.closeScalar();
            m.close();
            try std.testing.expectEqualSlices(u128, &ref.rows, &m.rows);
        }
    }
}
