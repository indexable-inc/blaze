//! Byte regexes. Leftmost-longest, including empty matches at EOF.
//! Input offsets must fit u32. Compiled routines borrow no DFA data.
const std = @import("std");
const builtin = @import("builtin");
pub const Match = extern struct { start: u32, end: u32 };
pub const DEAD = 0xffff;
const Bytes = std.StaticBitSet(256);
const Node = struct {
    chars: Bytes = Bytes.empty,
    next: u8,
    alt: ?u8 = null,
};
const Fragment = struct { first: u8, last: u8 };
const ParseError = error{ InvalidRegex, TooComplex };
const Thompson = struct {
    src: []const u8,
    nodes: [128]Node = undefined,
    count: u8 = 0,
    fn node(self: *Thompson) !u8 {
        const id = self.count;
        if (id == self.nodes.len) return error.TooComplex;
        self.count += 1;
        self.nodes[id] = .{ .next = id };
        return id;
    }
    fn take(self: *Thompson, ch: u8) bool {
        if (self.src.len == 0 or self.src[0] != ch) return false;
        self.src = self.src[1..];
        return true;
    }
    fn pop(self: *Thompson) !u8 {
        if (self.src.len == 0) return error.InvalidRegex;
        const ch = self.src[0];
        self.src = self.src[1..];
        return ch;
    }
    fn unit(self: *Thompson) !Bytes {
        var b = Bytes.empty;
        if (!self.take('\\')) {
            b.set(try self.pop());
            return b;
        }
        switch (try self.pop()) {
            'd' => b.setRangeValue(.{ .start = '0', .end = '9' + 1 }, true),
            'w' => {
                b.setRangeValue(.{ .start = '0', .end = '9' + 1 }, true);
                b.setRangeValue(.{ .start = 'a', .end = 'z' + 1 }, true);
                b.setRangeValue(.{ .start = 'A', .end = 'Z' + 1 }, true);
                b.set('_');
            },
            's' => for (" \t\n\r\x0b\x0c") |c| b.set(c),
            'n' => b.set('\n'),
            'r' => b.set('\r'),
            't' => b.set('\t'),
            else => |c| b.set(c),
        }
        return b;
    }
    fn chars(self: *Thompson) !Bytes {
        if (self.take('.')) {
            var b = Bytes.full;
            b.unset('\n');
            return b;
        }
        if (!self.take('[')) return self.unit();
        const invert = self.take('^');
        var b = Bytes.empty;
        while (!self.take(']')) {
            const left = try self.unit();
            if (self.src.len >= 2 and self.src[1] != ']' and self.take('-')) {
                const right = try self.unit();
                if (left.count() != 1 or right.count() != 1) return error.InvalidRegex;
                const lo = left.findFirstSet().?;
                const hi = right.findFirstSet().?;
                if (lo > hi) return error.InvalidRegex;
                b.setRangeValue(.{ .start = lo, .end = hi + 1 }, true);
            } else b.setUnion(left);
        }
        if (b.count() == 0) return error.InvalidRegex;
        if (invert) b.toggleAll();
        return b;
    }
    fn sequence(self: *Thompson) ParseError!Fragment {
        const first = try self.node();
        var tail = first;
        while (self.src.len != 0 and self.src[0] != ')' and self.src[0] != '|') {
            if (std.mem.indexOfScalar(u8, "*?+", self.src[0]) != null) return error.InvalidRegex;
            const f: Fragment = if (self.take('(')) blk: {
                const group = try self.expr();
                if (!self.take(')')) return error.InvalidRegex;
                break :blk group;
            } else blk: {
                const next = try self.node();
                const end = try self.node();
                const b = try self.chars();
                if (b.count() != 0) self.nodes[next] = .{ .chars = b, .next = end };
                break :blk .{ .first = next, .last = end };
            };
            self.nodes[tail].next = f.first;
            if (self.src.len != 0 and std.mem.indexOfScalar(u8, "*?+", self.src[0]) != null) {
                const q = try self.pop();
                const end = try self.node();
                if (q != '+') self.nodes[tail].alt = end;
                if (q != '?') self.nodes[f.last].alt = f.first;
                self.nodes[f.last].next = end;
                tail = end;
            } else tail = f.last;
        }
        return .{ .first = first, .last = tail };
    }
    fn expr(self: *Thompson) ParseError!Fragment {
        var f = try self.sequence();
        while (self.take('|')) {
            const rhs = try self.sequence();
            const first = try self.node();
            const end = try self.node();
            self.nodes[first] = .{ .next = f.first, .alt = rhs.first };
            self.nodes[rhs.last].next = end;
            self.nodes[f.last].next = end;
            f = .{ .first = first, .last = end };
        }
        return f;
    }
    fn closure(self: *const Thompson, start: u8, end: u8) u128 {
        var seen: u128 = 0;
        var pending = bit(start);
        var set: u128 = 0;
        while (pending != 0) {
            const i: u8 = @intCast(@ctz(pending));
            seen |= bit(i);
            const n = &self.nodes[i];
            if (i == end or n.chars.count() != 0) {
                set |= bit(i);
            } else {
                pending |= bit(n.next);
                if (n.alt) |j| pending |= bit(j);
            }
            pending &= ~seen;
        }
        return set;
    }
};
fn bit(i: u8) u128 {
    return @as(u128, 1) << @intCast(i);
}
pub const TableDfa = struct {
    transitions: [256][256]u16 = undefined,
    accept: std.StaticBitSet(256) = .empty,
    state_count: usize = 1,
    pub fn compile(pattern: []const u8) !TableDfa {
        var t = Thompson{ .src = pattern };
        const f = try t.expr();
        if (t.src.len != 0) return error.InvalidRegex;
        var d = TableDfa{};
        var sets: [256]u128 = undefined;
        sets[0] = t.closure(f.first, f.last);
        var i: usize = 0;
        while (i < d.state_count) : (i += 1) {
            var targets: [256]u128 = @splat(0);
            var active = sets[i];
            while (active != 0) : (active &= active - 1) {
                const id = @ctz(active);
                if (id == f.last) {
                    d.accept.set(i);
                    continue;
                }
                const n = &t.nodes[id];
                const target = t.closure(n.next, f.last);
                var iter = n.chars.iterator(.{});
                while (iter.next()) |c| targets[c] |= target;
            }
            for (&d.transitions[i], targets) |*slot, set| {
                if (set == 0) {
                    slot.* = DEAD;
                    continue;
                }
                var j: usize = 0;
                while (j < d.state_count and sets[j] != set) j += 1;
                if (j == d.state_count) {
                    if (j == sets.len) return error.TooComplex;
                    sets[j] = set;
                    d.state_count += 1;
                }
                slot.* = @intCast(j);
            }
        }
        return d;
    }
    pub fn findAll(d: *const TableDfa, input: []const u8, out: []Match) usize {
        std.debug.assert(input.len <= std.math.maxInt(u32));
        var start: usize = 0;
        var count: usize = 0;
        while (start <= input.len) {
            var state: u16 = 0;
            var last: ?usize = if (d.accept.isSet(0)) start else null;
            var pos = start;
            while (pos < input.len) {
                state = d.transitions[state][input[pos]];
                if (state == DEAD) break;
                pos += 1;
                if (d.accept.isSet(state)) last = pos;
            }
            if (last) |end| {
                if (count < out.len) out[count] = .{ .start = @intCast(start), .end = @intCast(end) };
                count += 1;
                start = @max(start + 1, end);
            } else start += 1;
        }
        return count;
    }
};

const Stage = struct {
    keys: [4]u8 = undefined,
    count: u32 = 0, // 0 = unused, 1..4 = literal set, 5 = range [keys[0]..keys[0]+keys[1]]
    offset: u32 = 0,
    cost: u32 = std.math.maxInt(u32),
};
const Filter = struct {
    s0: Stage = .{},
    s1: Stage = .{},

    fn byteCost(c: u8) u32 {
        return switch (c) {
            ' ', '\n' => 140,
            'e', 't', 'a', 'o', 'i', 'n', 's', 'r' => 75,
            'l', 'd', 'c', 'u', '_', 'm', 'f', 'p' => 30,
            'g', 'w', 'y', 'b', 'v', 'k', 'x', 'j', 'q', 'z' => 12,
            'A'...'Z', '0'...'9' => 5,
            else => 3,
        };
    }
    fn analyze(d: *const TableDfa) Filter {
        var f = Filter{};
        var frontier = std.StaticBitSet(256).empty;
        frontier.set(0);
        for (0..8) |k| {
            var next_frontier = std.StaticBitSet(256).empty;
            var chars = Bytes.empty;
            var it = frontier.iterator(.{});
            while (it.next()) |s| {
                if (d.accept.isSet(s)) break;
                for (d.transitions[s], 0..) |next, c| {
                    if (next == DEAD) continue;
                    chars.set(c);
                    next_frontier.set(next);
                }
            } else {
                const n = chars.count();
                if (n == 0) return .{};
                var cand = Stage{ .offset = @intCast(k), .cost = 0 };
                if (n <= 4) {
                    var cit = chars.iterator(.{});
                    while (cit.next()) |c| {
                        cand.keys[cand.count] = @intCast(c);
                        cand.count += 1;
                        cand.cost += byteCost(@intCast(c));
                    }
                } else if (n <= 64) {
                    const lo = chars.findFirstSet().?;
                    const hi = chars.findLastSet().?;
                    if (hi - lo + 1 == n) {
                        cand.count = 5;
                        cand.keys[0] = @intCast(lo);
                        cand.keys[1] = @intCast(hi - lo);
                        for (lo..hi + 1) |c| cand.cost += byteCost(@intCast(c));
                    }
                }
                if (cand.count != 0) {
                    if (cand.cost < f.s0.cost) {
                        f.s1 = f.s0;
                        f.s0 = cand;
                    } else if (cand.cost < f.s1.cost) f.s1 = cand;
                }
                frontier = next_frontier;
                continue;
            }
            break;
        }
        if (f.s0.cost <= 5) f.s1 = .{};
        return f;
    }
};
const scan = 256;
const attempt = 257;
const finish = 258;
const advance = 259;
const done = 260;
const candidate = 261;
const found = 262;
const skip = 263;
// x0..3 ABI arguments, x4 count, x5 start, x6 cursor, x7 last accept
// (or -1), w8 byte. Vector registers v8..15 are preserved.
const Emitter = struct {
    words: [8192]u32 = undefined,
    labels: [264]u32 = undefined,
    n: u32 = 0,

    fn put(e: *Emitter, word: u32) void {
        e.words[e.n] = word;
        e.n += 1;
    }
    fn mark(e: *Emitter, label: usize) void {
        e.labels[label] = e.n;
    }
    fn branch(e: *Emitter, op: u32, label: u32) void {
        e.put(op | (label << 5));
    }
    fn jump(e: *Emitter, label: u32) void {
        e.put(0x14000000 | label);
    }
    fn link(e: *Emitter) void {
        for (e.words[0..e.n], 0..) |*p, i| {
            const pc: u32 = @intCast(i);
            switch (p.* >> 24) {
                0x54, 0xb4, 0xb5 => p.* = (p.* & 0xff00001f) | (((e.labels[(p.* >> 5) & 511] -% pc) & 0x7ffff) << 5),
                0x14 => p.* = 0x14000000 | ((e.labels[p.* & 511] -% pc) & 0x3ffffff),
                else => {},
            }
        }
    }
    fn loadKeys(e: *Emitter, s: Stage, base: u32) void {
        const n: u32 = if (s.count == 5) 2 else s.count;
        for (s.keys[0..n], 0..) |key, i| {
            e.put(0x52800009 | (@as(u32, key) << 5));
            e.put(0x4e010d20 | (base + @as(u32, @intCast(i))));
        }
    }
    fn matchLane(e: *Emitter, s: Stage, lane: u32, base: u32) void {
        if (s.count == 5) {
            e.put(0x6e208400 | (base << 16) | (lane << 5) | lane);
            e.put(0x6e203c00 | (lane << 16) | ((base + 1) << 5) | lane);
            return;
        }
        var j: u32 = 1;
        while (j < s.count) : (j += 1) {
            e.put(0x6e208c04 | ((base + j) << 16) | (lane << 5));
            e.put(if (j == 1) 0x4ea41c85 else 0x4ea41ca5);
        }
        e.put(0x6e208c00 | (base << 16) | (lane << 5) | lane);
        if (s.count > 1) e.put(0x4ea51c00 | (lane << 5) | lane);
    }
    fn prefilter(e: *Emitter, f: Filter) void {
        e.loadKeys(f.s0, 16);
        e.put(0x9100000a | (f.s0.offset << 10));
        if (f.s1.count != 0) {
            e.loadKeys(f.s1, 20);
            e.put(0x91000011 | (f.s1.offset << 10));
        }
        const max_off = if (f.s1.count != 0) @max(f.s0.offset, f.s1.offset) else f.s0.offset;
        e.mark(scan);
        e.put(0xcb050029);
        e.put(0xf100013f | ((64 + max_off) << 10));
        e.branch(0x54000003, attempt);
        e.put(0x8b050149);
        if (f.s1.count != 0) e.put(0x8b050230);
        inline for (0..4) |i| e.put(0x3dc00120 | (i << 10) | i);
        inline for (0..4) |i| {
            e.matchLane(f.s0, i, 16);
            if (f.s1.count != 0) {
                e.put(0x3dc00206 | (i << 10));
                e.matchLane(f.s1, 6, 20);
                e.put(0x4e261c00 | (i << 5) | i);
            }
            // Pack each comparison into a nibble. The first set bit / 4
            // gives the exact candidate byte without rescanning a block.
            e.put(0x0f0c8404 | (i << 5));
            e.put(0x4e083c8b + i);
        }
        e.put(0xaa0c016f);
        e.put(0xaa0e01b0);
        e.put(0xaa1001ef);
        e.branch(0xb400000f, skip);
        inline for (0..3) |i| {
            e.branch(0xb500000b, found);
            e.put(0x910040a5);
            e.put(0xaa0c03eb + (i << 16));
        }
        e.mark(found);
        e.put(0xdac0016b);
        e.put(0xdac0116b);
        e.put(0x8b4b08a5);
        e.jump(attempt);
        e.mark(skip);
        e.put(0x910100a5);
        e.jump(scan);
    }
    fn emit(e: *Emitter, d: *const TableDfa, f: Filter) !void {
        e.put(0xaa1f03e4);
        e.put(0xaa1f03e5);
        if (f.s0.count != 0) e.prefilter(f) else e.mark(scan);
        e.mark(attempt);
        e.put(0xaa0503e6);
        e.put(0x92800007);
        for (d.transitions[0..d.state_count], 0..) |*row, i| {
            // At most three words per byte plus the state prologue.
            if (e.n + 800 > e.words.len) return error.CodeTooLarge;
            e.mark(i);
            if (d.accept.isSet(i)) e.put(0xaa0603e7);
            e.put(0xeb0100df);
            e.branch(0x54000000, finish);
            e.put(0x38666808);
            e.put(0x910004c6);
            var lo: u32 = 0;
            while (lo < 256) {
                const target = row[lo];
                var hi = lo;
                while (hi < 255 and row[hi + 1] == target) hi += 1;
                if (target != DEAD) {
                    if (hi == lo) {
                        e.put(0x7100011f | (lo << 10));
                        e.branch(0x54000000, target);
                    } else {
                        e.put(0x51000109 | (lo << 10));
                        e.put(0x7100013f | ((hi - lo) << 10));
                        e.branch(0x54000009, target);
                    }
                }
                lo = hi + 1;
            }
            e.jump(finish);
        }
        e.mark(finish);
        e.put(0xb10004ff); // cmn x7,#1
        e.branch(0x54000000, advance);
        e.put(0xeb03009f);
        e.branch(0x54000002, candidate);
        e.put(0xaa0780a9);
        e.put(0xf8247849);
        e.mark(candidate);
        e.put(0x91000484);
        e.put(0xeb0500ff);
        e.branch(0x54000000, advance);
        e.put(0xaa0703e5);
        e.jump(scan);
        e.mark(advance);
        e.put(0x910004a5);
        e.put(0xeb0100bf);
        e.branch(0x54000009, scan);
        e.mark(done);
        e.put(0xaa0403e0);
        e.put(0xd65f03c0);
        e.link();
    }
};
extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;
pub const FutamuraRegexJit = struct {
    arena: []align(std.heap.page_size_min) u8,
    compile_ns: u64,
    code_bytes: usize,
    state_count: usize,
    uses_neon_prefilter: bool,

    pub fn compile(io: std.Io, pattern: []const u8) !FutamuraRegexJit {
        if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.Unsupported;
        const Timestamp = std.Io.Clock.Timestamp;
        const start = Timestamp.now(io, .boot);
        const d = try TableDfa.compile(pattern);
        const f = Filter.analyze(&d);
        var e = Emitter{};
        try e.emit(&d, f);
        const bytes = std.mem.sliceAsBytes(e.words[0..e.n]);
        const arena = try std.posix.mmap(null, bytes.len, .{ .READ = true, .WRITE = true, .EXEC = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }, -1, 0);
        pthread_jit_write_protect_np(0);
        @memcpy(arena, bytes);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(arena.ptr, arena.len);
        return .{ .arena = arena, .compile_ns = @intCast(start.durationTo(Timestamp.now(io, .boot)).raw.nanoseconds), .state_count = d.state_count, .code_bytes = arena.len, .uses_neon_prefilter = f.s0.count != 0 };
    }
    pub fn deinit(self: *FutamuraRegexJit) void {
        std.posix.munmap(self.arena);
    }
    pub fn findAll(self: *const FutamuraRegexJit, input: []const u8, out: []Match) usize {
        std.debug.assert(input.len <= std.math.maxInt(u32));
        const entry: *const fn ([*]const u8, usize, [*]Match, usize) callconv(.c) usize = @ptrCast(self.arena.ptr);
        return entry(input.ptr, input.len, out.ptr, out.len);
    }
};

test "NEON nibble positions and every start key" {
    var jit = try FutamuraRegexJit.compile(std.testing.io, "a|b|c|d");
    defer jit.deinit();
    var input: [128]u8 = @splat('_');
    var out: [1]Match = undefined;
    for (0..64) |i| {
        input[i] = "abcd"[i % 4];
        try std.testing.expectEqual(1, jit.findAll(&input, &out));
        try std.testing.expectEqual(i, out[0].start);
        input[i] = '_';
    }
}
