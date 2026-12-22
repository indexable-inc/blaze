//! The state of an analysis at the start of each block. Blocks next to each other differ in a few values, so a row is
//! made of pages, and a page that did not change is the same one in both rows: memory follows what the blocks change,
//! not blocks times values. Equal pages have one number, so to load or join a page that is the same costs one comparison.
//! Of a body with thousands of exits to one block each exit differs from that block in most pages, so what two pages
//! make together is remembered.
const std = @import("std");
const A = std.mem.Allocator;

const page_len = 16;
const none = std.math.maxInt(u32);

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

/// `Word` starts as `.{}`, the state of a block that nothing reaches, and has `join(*Word, Word) bool`, which only adds.
pub fn States(comptime Word: type) type {
    return struct {
        a: A,
        width: usize,
        /// Words in a page. A narrow row is one short page.
        stride: usize,
        /// Pages in a row.
        span: usize,
        /// By row, then by page. 0 is the empty page.
        rows: []u32,
        /// Page by page.
        pages: std.ArrayList(Word) = .empty,
        users: std.ArrayList(usize) = .empty,
        /// How often the number of a page was given to another content.
        ages: std.ArrayList(u32) = .empty,
        free: std.ArrayList(u32) = .empty,
        /// Every page by its content.
        known: std.HashMapUnmanaged(u32, void, Content, 80) = .empty,
        /// What two pages make together, by a hash of both.
        sums: []Sum,
        /// The state being changed, and the page that each part of it was read from.
        state: []Word,
        from: []u32,
        /// The parts that can differ from the page they were read from, and a list of them.
        dirty: []bool,
        dirtied: std.ArrayList(u32),

        const Self = @This();
        const Sum = struct { to: u32 = none, from: u32 = none, to_age: u32 = 0, from_age: u32 = 0, both: u32 = 0, age: u32 = 0 };
        const Content = struct {
            s: *const Self,
            pub fn hash(c: Content, id: u32) u64 {
                return std.hash.Wyhash.hash(0, std.mem.sliceAsBytes(c.s.page(id)));
            }
            pub fn eql(_: Content, x: u32, y: u32) bool {
                return x == y;
            }
        };
        const Wanted = struct {
            s: *const Self,
            pub fn hash(_: Wanted, words: []const Word) u64 {
                return std.hash.Wyhash.hash(0, std.mem.sliceAsBytes(words));
            }
            pub fn eql(c: Wanted, words: []const Word, id: u32) bool {
                return same(words, c.s.page(id));
            }
        };

        pub fn init(a: A, rows: usize, width: usize) A.Error!Self {
            const stride = @max(1, @min(page_len, width));
            const span = std.math.divCeil(usize, width, stride) catch unreachable;
            const table = try a.alloc(u32, std.math.mul(usize, rows, span) catch return error.OutOfMemory);
            errdefer a.free(table);
            @memset(table, 0);
            const from = try a.alloc(u32, span);
            errdefer a.free(from);
            @memset(from, 0);
            const dirty = try a.alloc(bool, span);
            errdefer a.free(dirty);
            @memset(dirty, false);
            var dirtied: std.ArrayList(u32) = try .initCapacity(a, span);
            errdefer dirtied.deinit(a);
            // A small body has few pages to join, and a large one takes a table that is small beside it.
            const sums = try a.alloc(Sum, std.math.ceilPowerOfTwoAssert(usize, std.math.clamp(rows, 1, 1 << 14)));
            errdefer a.free(sums);
            @memset(sums, .{});
            // Whole pages. What lies behind the width stays empty.
            const state = try a.alloc(Word, span * stride);
            errdefer a.free(state);
            @memset(state, .{});
            var s: Self = .{ .a = a, .width = width, .stride = stride, .span = span, .rows = table, .state = state, .from = from, .dirty = dirty, .dirtied = dirtied, .sums = sums };
            errdefer s.forget();
            // One more than slots, so that it is never free.
            const empty: [page_len]Word = @splat(.{});
            const id = try s.intern(empty[0..stride]);
            std.debug.assert(id == 0);
            s.users.items[0] = 1 + table.len + from.len;
            return s;
        }

        pub fn deinit(s: *Self) void {
            s.a.free(s.rows);
            s.a.free(s.from);
            s.a.free(s.dirty);
            s.dirtied.deinit(s.a);
            s.a.free(s.state);
            s.a.free(s.sums);
            s.forget();
        }
        fn forget(s: *Self) void {
            s.pages.deinit(s.a);
            s.users.deinit(s.a);
            s.ages.deinit(s.a);
            s.free.deinit(s.a);
            s.known.deinit(s.a);
        }

        pub fn get(s: *const Self, i: usize) Word {
            return s.state[0..s.width][i];
        }
        /// A word to change.
        pub fn at(s: *Self, i: usize) *Word {
            const p = if (s.span == 1) 0 else i / page_len;
            if (!s.dirty[p]) {
                s.dirty[p] = true;
                s.dirtied.appendAssumeCapacity(@intCast(p));
            }
            return &s.state[0..s.width][i];
        }

        /// A word of a row.
        pub fn read(s: *const Self, row: usize, i: usize) Word {
            return s.page(s.rows[row * s.span + i / page_len])[i % page_len];
        }
        /// The first word from `i` on that is not in an empty page, of a row or, without one, of the state.
        pub fn after(s: *const Self, row: ?usize, i: usize) usize {
            var p = i / page_len;
            if (row) |r| {
                const ids = s.rows[r * s.span ..][0..s.span];
                while (p < s.span and ids[p] == 0) p += 1;
            } else while (p < s.span and s.from[p] == 0 and !s.dirty[p]) p += 1;
            return @min(@max(i, p * page_len), s.width);
        }

        /// Makes the state that of a row.
        pub fn load(s: *Self, row: usize) void {
            const ids = s.rows[row * s.span ..][0..s.span];
            for (s.dirtied.items) |i| {
                s.dirty[i] = false;
                if (ids[i] == s.from[i]) @memcpy(s.part(i), s.page(ids[i]));
            }
            s.dirtied.clearRetainingCapacity();
            for (ids, s.from, 0..) |id, *from, i| if (id != from.*) {
                @memcpy(s.part(i), s.page(id));
                s.hold(from, id);
            };
        }

        /// Makes a row that of the state.
        pub fn store(s: *Self, row: usize) A.Error!void {
            try s.settle();
            for (s.rows[row * s.span ..][0..s.span], s.from) |*to, from| s.hold(to, from);
        }

        /// Adds the state to a row. Whether that changed the row.
        pub fn join(s: *Self, row: usize) A.Error!bool {
            try s.settle();
            var changed = false;
            for (s.rows[row * s.span ..][0..s.span], s.from) |*to, from| {
                if (to.* == from) continue;
                const both = try s.sum(to.*, from);
                if (both == to.*) continue;
                changed = true;
                s.hold(to, both);
            }
            return changed;
        }
        fn settle(s: *Self) A.Error!void {
            for (s.dirtied.items) |i| {
                s.dirty[i] = false;
                s.hold(&s.from[i], try s.intern(s.part(i)));
            }
            s.dirtied.clearRetainingCapacity();
        }
        fn sum(s: *Self, to: u32, from: u32) A.Error!u32 {
            const ages = s.ages.items;
            const hit = &s.sums[(to *% 0x9e3779b1 ^ from *% 0x85ebca6b) >> 7 & s.sums.len - 1];
            if (hit.to == to and hit.from == from and hit.to_age == ages[to] and hit.from_age == ages[from] and hit.age == ages[hit.both]) return hit.both;
            var words: [page_len]Word = undefined;
            const all = words[0..s.stride];
            @memcpy(all, s.page(to));
            var more = false;
            for (all, s.page(from)) |*x, y| if (x.join(y)) {
                more = true;
            };
            const both = if (more) try s.intern(all) else to;
            hit.* = .{ .to = to, .from = from, .to_age = s.ages.items[to], .from_age = s.ages.items[from], .both = both, .age = s.ages.items[both] };
            return both;
        }

        fn part(s: *const Self, i: usize) []Word {
            return s.state[i * s.stride ..][0..s.stride];
        }

        fn page(s: *const Self, id: u32) []Word {
            return s.pages.items[id * s.stride ..][0..s.stride];
        }

        fn same(x: []const Word, y: []const Word) bool {
            return std.mem.eql(u8, std.mem.sliceAsBytes(x), std.mem.sliceAsBytes(y));
        }

        fn hold(s: *Self, slot: *u32, id: u32) void {
            const old = slot.*;
            if (old == id) return;
            s.users.items[id] += 1;
            slot.* = id;
            s.drop(old);
        }

        fn drop(s: *Self, id: u32) void {
            s.users.items[id] -= 1;
            if (s.users.items[id] != 0) return;
            _ = s.known.removeContext(id, .{ .s = s });
            s.ages.items[id] += 1;
            // There is room: see `intern`.
            s.free.appendAssumeCapacity(id);
        }

        /// The page with this content, which lies outside the pages: they can move. Nobody holds a new one yet.
        fn intern(s: *Self, content: []const Word) A.Error!u32 {
            const slot = try s.known.getOrPutContextAdapted(s.a, content, Wanted{ .s = s }, .{ .s = s });
            if (slot.found_existing) return slot.key_ptr.*;
            errdefer s.known.removeByPtr(slot.key_ptr);
            const id = s.free.pop() orelse id: {
                const n = std.math.cast(u32, s.users.items.len) orelse return error.OutOfMemory;
                if (n == none) return error.OutOfMemory;
                try s.users.ensureUnusedCapacity(s.a, 1);
                try s.ages.ensureUnusedCapacity(s.a, 1);
                try s.free.ensureTotalCapacity(s.a, s.users.capacity);
                _ = try s.pages.addManyAsSlice(s.a, s.stride);
                s.users.appendAssumeCapacity(0);
                s.ages.appendAssumeCapacity(0);
                break :id n;
            };
            slot.key_ptr.* = id;
            @memcpy(s.page(id), content);
            return id;
        }

        comptime {
            // Pages are compared as bytes.
            std.debug.assert(std.meta.hasUniqueRepresentation(Word));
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
    for ([_]usize{ 0, 1, page_len, page_len * 3 + 5 }) |width| {
        const rows = 24;
        var s: States(Bits) = try .init(t.allocator, rows, width);
        defer s.deinit();
        const dense = try t.allocator.alloc(Bits, rows * width);
        defer t.allocator.free(dense);
        @memset(dense, .{});
        const state = try t.allocator.alloc(Bits, width);
        defer t.allocator.free(state);
        @memset(state, .{});
        for (0..6000) |_| {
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
                    for (dense[row * width ..][0..width], state) |*x, y| if (x.join(y)) {
                        changed = true;
                    };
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
        // Every page is in use or free.
        for (s.users.items, 0..) |users, id| {
            const held = std.mem.countScalar(u32, s.rows, @intCast(id)) + std.mem.countScalar(u32, s.from, @intCast(id));
            try t.expectEqual(held + @intFromBool(id == 0), users);
            try t.expectEqual(users == 0, std.mem.findScalar(u32, s.free.items, @intCast(id)) != null);
        }
        try t.expect(s.users.items.len <= rows * s.span + s.span + 2);
        try t.expectEqual(s.users.items.len - s.free.items.len, s.known.count());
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
    try t.expect(s.users.items.len <= rows + 1);
}
