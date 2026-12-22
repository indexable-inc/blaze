//! The state of an analysis at the start of each block. Blocks next to each other differ in a few values, so a row is
//! made of pages, and a page that did not change is the same one in both rows: memory follows what the blocks change,
//! not blocks times values. A page that the state still shares with its row costs one comparison of two numbers, so time
//! follows the changes too.
const std = @import("std");
const A = std.mem.Allocator;

const page_len = 16;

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
        free: std.ArrayList(u32) = .empty,
        /// The state being changed, and the page that each part of it was read from.
        state: []Word,
        from: []u32,
        /// The parts that can differ from the page they were read from, and a list of them.
        dirty: []bool,
        dirtied: std.ArrayList(u32),

        const Self = @This();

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
            // Whole pages. What lies behind the width stays empty.
            const state = try a.alloc(Word, span * stride);
            errdefer a.free(state);
            @memset(state, .{});
            var s: Self = .{ .a = a, .width = width, .stride = stride, .span = span, .rows = table, .state = state, .from = from, .dirty = dirty, .dirtied = dirtied };
            errdefer s.pages.deinit(a);
            try s.pages.appendNTimes(a, .{}, stride);
            // One more than slots, so that it is never free.
            try s.users.append(a, 1 + table.len + from.len);
            return s;
        }

        pub fn deinit(s: *Self) void {
            s.a.free(s.rows);
            s.a.free(s.from);
            s.a.free(s.dirty);
            s.dirtied.deinit(s.a);
            s.a.free(s.state);
            s.pages.deinit(s.a);
            s.users.deinit(s.a);
            s.free.deinit(s.a);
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

        /// Adds the state to a row. Whether that changed the row.
        pub fn join(s: *Self, row: usize) A.Error!bool {
            for (s.dirtied.items) |i| s.dirty[i] = !same(s.part(i), s.page(s.from[i]));
            var changed = false;
            for (s.rows[row * s.span ..][0..s.span], s.from, 0..) |*to, *from, i| {
                if (to.* == from.* and !s.dirty[i]) continue;
                const state = s.part(i);
                var sum: [page_len]Word = undefined;
                const all = sum[0..s.stride];
                @memcpy(all, s.page(to.*));
                var more = false;
                for (all, state) |*x, y| if (x.join(y)) {
                    more = true;
                };
                if (!more) continue;
                changed = true;
                if (same(all, state)) {
                    // The next blocks take the page from here.
                    if (s.dirty[i]) {
                        try s.publish(from, state);
                        s.dirty[i] = false;
                    }
                    s.hold(to, from.*);
                } else if (s.users.items[to.*] == 1) @memcpy(s.page(to.*), all) else try s.publish(to, all);
            }
            var kept: usize = 0;
            for (s.dirtied.items) |i| if (s.dirty[i]) {
                s.dirtied.items[kept] = i;
                kept += 1;
            };
            s.dirtied.shrinkRetainingCapacity(kept);
            return changed;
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
            // There is room: see `publish`.
            if (s.users.items[id] == 0) s.free.appendAssumeCapacity(id);
        }

        /// `content` lies outside the pages, which can move.
        fn publish(s: *Self, slot: *u32, content: []const Word) A.Error!void {
            const id = s.free.pop() orelse id: {
                const n = s.users.items.len;
                try s.users.ensureUnusedCapacity(s.a, 1);
                try s.free.ensureTotalCapacity(s.a, s.users.capacity);
                _ = try s.pages.addManyAsSlice(s.a, s.stride);
                s.users.appendAssumeCapacity(0);
                break :id std.math.cast(u32, n) orelse return error.OutOfMemory;
            };
            @memcpy(s.page(id), content);
            s.users.items[id] = 1;
            const old = slot.*;
            slot.* = id;
            s.drop(old);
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
            for (dense[row * width ..][0..width], 0..) |v, i| try t.expectEqual(v, s.get(i));
        }
        // Every page is in use or free.
        for (s.users.items, 0..) |users, id| {
            const held = std.mem.countScalar(u32, s.rows, @intCast(id)) + std.mem.countScalar(u32, s.from, @intCast(id));
            try t.expectEqual(held + @intFromBool(id == 0), users);
            try t.expectEqual(users == 0, std.mem.findScalar(u32, s.free.items, @intCast(id)) != null);
        }
        try t.expect(s.users.items.len <= rows * s.span + s.span + 2);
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
