//! The state of an analysis at the start of each block. Blocks next to each other differ in a few values, so a row is
//! a tree of pages, and a part that did not change is the same one in both rows: memory follows what the blocks change,
//! not blocks times values. Equal parts have one number, so a load or a join walks down only where two rows differ.
//! A row of one page is kept as it is: at most a page for each block, which costs less than to find equal ones.
//! Of a body with thousands of exits to one block each exit differs from that block in most pages, so what two parts
//! make together is remembered.
const std = @import("std");
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const math = std.math;
const mem = std.mem;

const page_len = 16;
const none = math.maxInt(u32);

/// The words that hold the bits from `at` to `end`.
pub const Masks = struct {
    at: u32,
    end: u32,

    pub fn next(it: *Masks) ?struct { word: usize, bits: u64 } {
        if (it.at >= it.end) return null;
        const low = it.at % 64;
        const n = @min(64 - low, it.end - it.at);
        const bits = (if (n == 64) ~@as(u64, 0) else (@as(u64, 1) << @intCast(n)) - 1) << @intCast(low);
        defer it.at += n;
        return .{ .word = it.at / 64, .bits = bits };
    }
};

/// Pages of one size, each content once. The holder of a number counts itself in `users`.
fn Pool(comptime T: type) type {
    return struct {
        len: usize,
        items: ArrayList(T) = .empty,
        /// Of each content, so that the table grows without a look at the pages.
        hashes: ArrayList(u64) = .empty,
        users: ArrayList(usize) = .empty,
        /// How often the number of a page was given to another content.
        ages: ArrayList(u32) = .empty,
        free: ArrayList(u32) = .empty,
        /// Every page by its content.
        known: std.HashMapUnmanaged(u32, void, Content, 80) = .empty,
        /// What two pages make together, by a hash of both.
        sums: []Sum,

        const P = @This();
        const Sum = struct {
            to: u32 = none,
            from: u32 = none,
            to_age: u32 = 0,
            from_age: u32 = 0,
            both: u32 = 0,
            age: u32 = 0,
        };
        const Content = struct {
            p: *const P,

            pub fn hash(c: Content, id: u32) u64 {
                return c.p.hashes.items[id];
            }

            pub fn eql(_: Content, x: u32, y: u32) bool {
                return x == y;
            }
        };
        const Wanted = struct {
            p: *const P,
            hash_: u64,

            pub fn hash(c: Wanted, _: []const T) u64 {
                return c.hash_;
            }

            pub fn eql(c: Wanted, words: []const T, id: u32) bool {
                return c.p.hashes.items[id] == c.hash_ and
                    mem.eql(u8, mem.sliceAsBytes(words), mem.sliceAsBytes(c.p.get(id)));
            }
        };

        /// Page 0 is `empty`, and never free.
        fn init(a: A, empty: []const T, memory: usize) A.Error!P {
            const sums = try a.alloc(Sum, memory);
            @memset(sums, .{});
            var p: P = .{ .len = empty.len, .sums = sums };
            errdefer p.deinit(a);
            const first = try p.intern(a, empty);
            std.debug.assert(first.new and first.id == 0);
            p.users.items[0] = 1;
            return p;
        }

        fn deinit(p: *P, a: A) void {
            a.free(p.sums);
            p.items.deinit(a);
            p.hashes.deinit(a);
            p.users.deinit(a);
            p.ages.deinit(a);
            p.free.deinit(a);
            p.known.deinit(a);
        }

        fn get(p: *const P, id: u32) []T {
            return p.items.items[id * p.len ..][0..p.len];
        }

        /// The page with this content, which lies outside the pool: pages can move. Nobody holds a new one yet.
        fn intern(p: *P, a: A, content: []const T) A.Error!struct { id: u32, new: bool } {
            const hash = std.hash.Wyhash.hash(0, mem.sliceAsBytes(content));
            const slot = try p.known.getOrPutContextAdapted(a, content, Wanted{ .p = p, .hash_ = hash }, .{ .p = p });
            if (slot.found_existing) return .{ .id = slot.key_ptr.*, .new = false };
            errdefer p.known.removeByPtr(slot.key_ptr);
            const id = p.free.pop() orelse id: {
                const n = math.cast(u32, p.users.items.len) orelse return error.OutOfMemory;
                if (n == none) return error.OutOfMemory;
                try p.hashes.ensureUnusedCapacity(a, 1);
                try p.users.ensureUnusedCapacity(a, 1);
                try p.ages.ensureUnusedCapacity(a, 1);
                try p.free.ensureTotalCapacity(a, p.users.capacity);
                _ = try p.items.addManyAsSlice(a, p.len);
                p.hashes.appendAssumeCapacity(hash);
                p.users.appendAssumeCapacity(0);
                p.ages.appendAssumeCapacity(0);
                break :id n;
            };
            slot.key_ptr.* = id;
            p.hashes.items[id] = hash;
            @memcpy(p.get(id), content);
            return .{ .id = id, .new = true };
        }

        /// Whether that was the last user. The content stays until the next `intern`.
        fn leave(p: *P, id: u32) bool {
            p.users.items[id] -= 1;
            if (p.users.items[id] != 0) return false;
            _ = p.known.removeContext(id, .{ .p = p });
            p.ages.items[id] += 1;
            // There is room: see `intern`.
            p.free.appendAssumeCapacity(id);
            return true;
        }

        fn slotOf(p: *P, to: u32, from: u32) *Sum {
            return &p.sums[(to *% 0x9e3779b1 ^ from *% 0x85ebca6b) >> 7 & p.sums.len - 1];
        }

        fn recall(p: *P, to: u32, from: u32) ?u32 {
            const ages = p.ages.items;
            const hit = p.slotOf(to, from);
            return if (hit.to == to and
                hit.from == from and
                hit.to_age == ages[to] and
                hit.from_age == ages[from] and
                hit.age == ages[hit.both]) hit.both else null;
        }

        fn remember(p: *P, to: u32, from: u32, both: u32) void {
            const ages = p.ages.items;
            p.slotOf(to, from).* = .{
                .to = to,
                .from = from,
                .to_age = ages[to],
                .from_age = ages[from],
                .both = both,
                .age = ages[both],
            };
        }

        comptime {
            // Pages are compared as bytes.
            std.debug.assert(std.meta.hasUniqueRepresentation(T));
        }
    };
}

/// `Word` starts as `.{}`, the state of a block that nothing reaches, and has `join(*Word, Word) bool`, which only
/// adds.
pub fn States(comptime Word: type) type {
    return struct {
        a: A,
        width: usize,
        /// Words in a leaf. A narrow row is one short leaf.
        stride: usize,
        /// Leaves in a row.
        span: usize,
        /// Each row of one page, one after the other. Then there is no tree, and nothing is `dirty`.
        flat: ?[]Word = null,
        /// The top of each row's tree. In every pool 0 is the empty part.
        rows: []u32,
        leaves: Pool(Word),
        /// Numbers of parts one level down, from the level above the leaves to the top.
        inner: []Pool(u32),
        /// The state being changed, and the tree that it was read from.
        state: []Word,
        root: u32 = 0,
        /// The leaves that can differ from that tree, one bit each, and a list of them.
        dirty: []u64,
        dirtied: ArrayList(u32),

        const Self = @This();

        pub fn init(a: A, rows: usize, width: usize) A.Error!Self {
            const stride = @max(1, @min(page_len, width));
            const span = math.divCeil(usize, width, stride) catch unreachable;
            if (span <= 1) {
                const flat = try a.alloc(Word, math.mul(usize, rows, width) catch return error.OutOfMemory);
                errdefer a.free(flat);
                @memset(flat, .{});
                const state = try a.alloc(Word, width);
                @memset(state, .{});
                return .{
                    .a = a,
                    .width = width,
                    .stride = stride,
                    .span = span,
                    .flat = flat,
                    .rows = &.{},
                    .leaves = .{ .len = stride, .sums = &.{} },
                    .inner = &.{},
                    .state = state,
                    .dirty = &.{},
                    .dirtied = .empty,
                };
            }
            const table = try a.alloc(u32, rows);
            errdefer a.free(table);
            @memset(table, 0);
            const dirty = try a.alloc(u64, span / 64 + 1);
            errdefer a.free(dirty);
            @memset(dirty, 0);
            var dirtied: ArrayList(u32) = try .initCapacity(a, span);
            errdefer dirtied.deinit(a);
            // Whole leaves. What lies behind the width stays empty.
            const state = try a.alloc(Word, span * stride);
            errdefer a.free(state);
            @memset(state, .{});
            // A table that is small beside the body.
            const memory = math.ceilPowerOfTwoAssert(usize, math.clamp(rows, 1, 1 << 14));
            const empty: [page_len]Word = @splat(.{});
            var leaves: Pool(Word) = try .init(a, empty[0..stride], memory);
            errdefer leaves.deinit(a);
            var depth: usize = 0;
            var covered: usize = 1;
            while (covered < span) : (covered *|= page_len) depth += 1;
            const inner = try a.alloc(Pool(u32), depth);
            errdefer a.free(inner);
            for (inner, 0..) |*pool, i| {
                errdefer for (inner[0..i]) |*made| made.deinit(a);
                pool.* = try .init(a, &@as([page_len]u32, @splat(0)), memory);
            }
            return .{
                .a = a,
                .width = width,
                .stride = stride,
                .span = span,
                .rows = table,
                .leaves = leaves,
                .inner = inner,
                .state = state,
                .dirty = dirty,
                .dirtied = dirtied,
            };
        }

        pub fn deinit(s: *Self) void {
            if (s.flat) |flat| s.a.free(flat);
            s.a.free(s.rows);
            s.a.free(s.dirty);
            s.dirtied.deinit(s.a);
            s.a.free(s.state);
            s.leaves.deinit(s.a);
            for (s.inner) |*pool| pool.deinit(s.a);
            s.a.free(s.inner);
        }

        pub fn get(s: *const Self, i: usize) Word {
            return s.state[0..s.width][i];
        }

        /// A word to change.
        pub fn at(s: *Self, i: usize) *Word {
            if (s.flat != null) return &s.state[i];
            const p = i / page_len;
            const bit = @as(u64, 1) << @truncate(p);
            if (s.dirty[p / 64] & bit == 0) {
                s.dirty[p / 64] |= bit;
                s.dirtied.appendAssumeCapacity(@intCast(p));
            }
            return &s.state[0..s.width][i];
        }

        fn rowOf(s: *const Self, flat: []Word, row: usize) []Word {
            return flat[row * s.width ..][0..s.width];
        }

        /// A word of a row.
        pub fn read(s: *const Self, row: usize, i: usize) Word {
            if (s.flat) |flat| return s.rowOf(flat, row)[i];
            return s.leaves.get(s.leaf(s.rows[row], i / page_len))[i % page_len];
        }

        /// No word from `i` to the answer has anything, in a row or, without one, in the state.
        pub fn after(s: *const Self, row: ?usize, i: usize) usize {
            if (s.flat) |flat| {
                const words = if (row) |r| s.rowOf(flat, r) else s.state;
                var next = i;
                while (next < s.width and std.meta.eql(words[next], Word{})) next += 1;
                return @min(next, s.width);
            }
            const p = i / page_len;
            if (p >= s.span) return s.width;
            var next = s.seek(s.inner.len, if (row) |r| s.rows[r] else s.root, p);
            if (row == null and s.dirtied.items.len != 0) {
                var word = p / 64;
                var bits = s.dirty[word] & ~@as(u64, 0) << @truncate(p);
                while (bits == 0 and word * 64 < next and word + 1 < s.dirty.len) {
                    word += 1;
                    bits = s.dirty[word];
                }
                if (bits != 0) next = @min(next, word * 64 + @ctz(bits));
            }
            return @min(@max(i, next *| page_len), s.width);
        }

        /// The first leaf from `p` on, counted from where the part starts, that is not empty.
        fn seek(s: *const Self, level: usize, id: u32, p: usize) usize {
            if (id == 0) return none;
            if (level == 0) return p;
            const size = reach(level - 1);
            const kids = s.inner[level - 1].get(id);
            var from = p % size;
            for (kids[p / size ..], p / size..) |kid, k| {
                const found = s.seek(level - 1, kid, from);
                if (found != none) return k * size + found;
                from = 0;
            }
            return none;
        }

        /// Leaves below a part of this level.
        fn reach(level: usize) usize {
            return @as(usize, 1) << @intCast(math.log2_int(usize, page_len) * level);
        }

        /// The leaf at `p` below the top `id`.
        fn leaf(s: *const Self, id: u32, p: usize) u32 {
            var part_ = id;
            var level = s.inner.len;
            while (level != 0) {
                level -= 1;
                part_ = s.inner[level].get(part_)[p / reach(level) % page_len];
            }
            return part_;
        }

        /// Makes the state that of a row.
        pub fn load(s: *Self, row: usize) void {
            if (s.flat) |flat| return @memcpy(s.state, s.rowOf(flat, row));
            const to = s.rows[row];
            for (s.dirtied.items) |i| {
                s.dirty[i / 64] = 0;
                @memcpy(s.part(i), s.leaves.get(s.leaf(to, i)));
            }
            s.dirtied.clearRetainingCapacity();
            s.move(s.inner.len, s.root, to, 0);
            s.hold(&s.root, to);
        }

        /// Copies the leaves below `to` that are not the ones below `from`.
        fn move(s: *Self, level: usize, from: u32, to: u32, first: usize) void {
            if (from == to) return;
            if (level == 0) return @memcpy(s.part(first), s.leaves.get(to));
            const pool = &s.inner[level - 1];
            for (pool.get(from), pool.get(to), 0..) |x, y, k| s.move(level - 1, x, y, first + k * reach(level - 1));
        }

        /// Makes a row that of the state.
        pub fn store(s: *Self, row: usize) A.Error!void {
            if (s.flat) |flat| return @memcpy(s.rowOf(flat, row), s.state);
            try s.settle();
            s.hold(&s.rows[row], s.root);
        }

        /// Adds the state to a row. Whether that changed the row.
        pub fn join(s: *Self, row: usize) A.Error!bool {
            if (s.flat) |flat| {
                var more = false;
                for (s.rowOf(flat, row), s.state) |*to, from| {
                    if (to.join(from)) {
                        more = true;
                    }
                }
                return more;
            }
            try s.settle();
            const to = &s.rows[row];
            const both = try s.sum(s.inner.len, to.*, s.root);
            if (both == to.*) return false;
            s.hold(to, both);
            return true;
        }

        fn settle(s: *Self) A.Error!void {
            for (s.dirtied.items) |i| {
                s.dirty[i / 64] = 0;
                const new = (try s.leaves.intern(s.a, s.part(i))).id;
                if (new != s.leaf(s.root, i)) s.hold(&s.root, try s.replace(s.inner.len, s.root, i, new));
            }
            s.dirtied.clearRetainingCapacity();
        }

        fn replace(s: *Self, level: usize, id: u32, i: usize, new: u32) A.Error!u32 {
            if (level == 0) return new;
            var kids = s.inner[level - 1].get(id)[0..page_len].*;
            const kid = &kids[i / reach(level - 1) % page_len];
            kid.* = try s.replace(level - 1, kid.*, i, new);
            return s.make(level, &kids);
        }

        fn make(s: *Self, level: usize, kids: *const [page_len]u32) A.Error!u32 {
            const made = try s.inner[level - 1].intern(s.a, kids);
            if (made.new) {
                for (kids) |kid| {
                    s.usersOf(level - 1)[kid] += 1;
                }
            }
            return made.id;
        }

        /// Nobody holds the answer yet, when it is new.
        fn sum(s: *Self, level: usize, to: u32, from: u32) A.Error!u32 {
            if (to == from or from == 0) return to;
            if (to == 0) return from;
            var more = false;
            if (level == 0) {
                if (s.leaves.recall(to, from)) |both| return both;
                var words: [page_len]Word = undefined;
                const all = words[0..s.stride];
                @memcpy(all, s.leaves.get(to));
                for (all, s.leaves.get(from)) |*x, y| {
                    if (x.join(y)) {
                        more = true;
                    }
                }
                const both = if (more) (try s.leaves.intern(s.a, all)).id else to;
                s.leaves.remember(to, from, both);
                return both;
            }
            const pool = &s.inner[level - 1];
            if (pool.recall(to, from)) |both| return both;
            var kids = pool.get(to)[0..page_len].*;
            const others = pool.get(from)[0..page_len].*;
            for (&kids, others) |*x, y| {
                const both = try s.sum(level - 1, x.*, y);
                if (both == x.*) continue;
                x.* = both;
                more = true;
            }
            const both = if (more) try s.make(level, &kids) else to;
            pool.remember(to, from, both);
            return both;
        }

        fn part(s: *const Self, i: usize) []Word {
            return s.state[i * s.stride ..][0..s.stride];
        }

        fn usersOf(s: *Self, level: usize) []usize {
            return if (level == 0) s.leaves.users.items else s.inner[level - 1].users.items;
        }

        /// `slot` is the top of a tree.
        fn hold(s: *Self, slot: *u32, id: u32) void {
            const old = slot.*;
            if (old == id) return;
            s.usersOf(s.inner.len)[id] += 1;
            slot.* = id;
            s.drop(s.inner.len, old);
        }

        /// Every slot starts with 0 and nobody counted it, so nobody counts it here.
        fn drop(s: *Self, level: usize, id: u32) void {
            if (id == 0) return;
            if (level == 0) {
                _ = s.leaves.leave(id);
            } else if (s.inner[level - 1].leave(id)) {
                for (s.inner[level - 1].get(id)) |kid| s.drop(level - 1, kid);
            }
        }
    };
}

const Bits = struct {
    x: u64 = 0,
    y: u64 = 0,

    pub fn join(self: *Bits, src: Bits) bool {
        const old = self.*;
        self.x |= src.x;
        self.y |= src.y;
        return old.x != self.x or old.y != self.y;
    }
};

test "rust.flow states of blocks are those of a dense table" {
    const t = std.testing;
    var prng = std.Random.DefaultPrng.init(7);
    const r = prng.random();
    for ([_]usize{ 0, 1, page_len, page_len * 3 + 5, page_len * page_len * 5 + 3 }) |width| {
        const rows = 24;
        var s: States(Bits) = try .init(t.allocator, rows, width);
        defer s.deinit();
        const dense = try t.allocator.alloc(Bits, rows * width);
        defer t.allocator.free(dense);
        @memset(dense, .{});
        const state = try t.allocator.alloc(Bits, width);
        defer t.allocator.free(state);
        @memset(state, .{});
        for (0..if (width > 1000) @as(usize, 1500) else 6000) |_| {
            const row = r.uintLessThan(usize, rows);
            switch (r.uintLessThan(u8, 8)) {
                0, 1 => {
                    s.load(row);
                    @memcpy(state, dense[row * width ..][0..width]);
                },
                2, 3, 4 => if (width != 0) {
                    const i = r.uintLessThan(usize, width);
                    const v: Bits = .{ .x = @as(u64, 1) << r.int(u6), .y = if (r.boolean()) 0 else 1 };
                    s.at(i).* = v;
                    state[i] = v;
                },
                else => {
                    var changed = false;
                    for (dense[row * width ..][0..width], state) |*x, y| {
                        if (x.join(y)) {
                            changed = true;
                        }
                    }
                    try t.expectEqual(changed, try s.join(row));
                },
            }
            for (state, 0..) |v, i| try t.expectEqual(v, s.get(i));
        }
        for (0..rows) |row| {
            s.load(row);
            for (dense[row * width ..][0..width], 0..) |v, i| {
                try t.expectEqual(v, s.get(i));
                try t.expectEqual(v, s.read(row, i));
            }
            for ([_]?usize{ row, null }) |from| {
                var next: usize = 0;
                for (dense[row * width ..][0..width], 0..) |v, i| {
                    if (next == i) next = s.after(from, i);
                    if (next == i) next += 1 else try t.expectEqual(Bits{}, v);
                }
            }
            try s.store(row);
        }
        if (s.flat != null) continue;
        // Every part but the empty one counts its users, and is free without one.
        for (0..s.inner.len + 1) |level| {
            const users = try t.allocator.dupe(usize, s.usersOf(level));
            defer t.allocator.free(users);
            const free = if (level == 0) s.leaves.free.items else s.inner[level - 1].free.items;
            for (free) |id| try t.expectEqual(0, users[id]);
            var unused: usize = 0;
            for (users[1..]) |n| unused += @intFromBool(n == 0);
            try t.expectEqual(free.len, unused);
            try t.expectEqual(
                users.len - free.len,
                if (level == 0) s.leaves.known.count() else s.inner[level - 1].known.count(),
            );
            if (level == s.inner.len) {
                for (s.rows) |id| users[id] -|= 1;
                users[s.root] -|= 1;
            } else for (s.usersOf(level + 1), 0..) |n, id| {
                if (id != 0 and n != 0) {
                    for (s.inner[level].get(@intCast(id))) |kid| users[kid] -|= 1;
                }
            }
            for (users[1..]) |n| try t.expectEqual(0, n);
        }
    }
}

test "rust.flow states take memory for what blocks change" {
    const t = std.testing;
    const rows = 4000;
    const width = 1000;
    var s: States(Bits) = try .init(t.allocator, rows, width);
    defer s.deinit();
    _ = try s.join(0);
    for (0..rows - 1) |row| {
        s.load(row);
        s.at(row % width).x |= 1;
        try t.expect(try s.join(row + 1));
    }
    try t.expect(s.leaves.users.items.len <= rows + 1);
    for (s.inner) |pool| try t.expect(pool.users.items.len <= rows + 1);
}
