const std = @import("std");
const arm = @import("builtin").cpu.arch == .aarch64;
const Allocator = std.mem.Allocator;
const all = ~@as(u64, 0);

pub const Kind = enum(u3) { ident, number, string, raw_string, char_lit, punct };
pub const Token = packed struct(u64) {
    start: u32,
    len: u29,
    kind: Kind,
    pub inline fn end(self: Token) u32 {
        return self.start + self.len;
    }
};

pub fn prefixXor(bits: u64) u64 {
    if (comptime @import("builtin").cpu.has(.aarch64, .aes)) {
        const Pair = @Vector(2, u64);
        const product = asm (
            \\ pmull %[out].1q, %[a].1d, %[b].1d
            : [out] "=x" (-> Pair),
            : [a] "x" (Pair{ bits, 0 }),
              [b] "x" (Pair{ all, 0 }),
        );
        return product[0];
    }
    var p = bits;
    inline for (.{ 1, 2, 4, 8, 16, 32 }) |shift| p ^= p << shift;
    return p;
}

// Carry means that byte zero follows an odd number of backslashes.
// Adding each start propagates to the first zero after its run.
pub fn escaped(sl: u64, carry: *bool) u64 {
    const even = 0x5555555555555555;
    const starts = sl & ~(sl << 1);
    const incoming: u64 = @intFromBool(carry.*);
    const ev = starts & even & ~incoming;
    const odd = starts ^ ev;
    const sum = @addWithOverflow(sl, odd);
    carry.* = sum[1] != 0;
    return ((((sl +% ev) ^ sl) & ~@as(u64, even)) | ((sum[0] ^ sl) & even) | incoming);
}

const V = @Vector(16, u8);
const Quad = [4]V;
inline fn splat(c: u8) V {
    return @splat(c);
}
inline fn pair(a: V, b: V) V {
    return asm (
        \\ addp %[out].16b, %[a].16b, %[b].16b
        : [out] "=x" (-> V),
        : [a] "x" (a),
          [b] "x" (b),
    );
}
inline fn pack(v: Quad) u64 {
    if (!arm) {
        var m: u64 = 0;
        inline for (0..4) |i| m |= @as(u64, @as(u16, @bitCast(v[i] != splat(0)))) << (16 * i);
        return m;
    }
    const weights = V{ 1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128 };
    const a = pair(v[0] & weights, v[1] & weights);
    const b = pair(v[2] & weights, v[3] & weights);
    const c = pair(a, b);
    const halves: @Vector(2, u64) = @bitCast(pair(c, c));
    return halves[0];
}
inline fn eq(q: Quad, c: u8) u64 {
    var v: Quad = undefined;
    inline for (0..4) |i| v[i] = @select(u8, q[i] == splat(c), splat(255), splat(0));
    return pack(v);
}
fn load(src: []const u8) Quad {
    if (src.len >= 64) return @bitCast(src[0..64].*);
    var tail = @as([64]u8, @splat(' '));
    @memcpy(tail[0..src.len], src);
    return @bitCast(tail);
}
const Masks = struct {
    ws: u64,
    ident: u64,
    special: u64,
    inline fn init(q: Quad) Masks {
        var specials: Quad = undefined;
        var ids: Quad = undefined;
        var spaces: Quad = undefined;
        inline for (0..4) |i| {
            const x = q[i];
            specials[i] = @select(u8, (x == splat('"')) | (x == splat('/')) | (x == splat('\'')), splat(255), splat(0));
            const alpha = ((x | splat(32)) -% splat('a')) <= splat(25);
            const digit = (x -% splat('0')) <= splat(9);
            ids[i] = @select(u8, alpha | digit | (x == splat('_')) | (x >= splat(128)), splat(255), splat(0));
            spaces[i] = @select(u8, (x == splat(' ')) | ((x -% splat(9)) <= splat(4)), splat(255), splat(0));
        }
        const ws = pack(spaces);
        const id = pack(ids);
        return .{ .ws = ws, .ident = id, .special = pack(specials) };
    }
};
fn ident(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '_' or c >= 128;
}
fn rawEnd(s: []const u8, i: usize) ?usize {
    var j = i + 1;
    while (j < s.len and s[j] == '#') j += 1;
    if (j == s.len or s[j] != '"') return null;
    const hashes = s[i + 1 .. j];
    j += 1;
    while (std.mem.findScalarPos(u8, s, j, '"')) |p| {
        j = p + 1;
        if (std.mem.startsWith(u8, s[j..], hashes)) return j + hashes.len;
    }
    return s.len;
}
// An apostrophe followed by an identifier without a closing tick starts a lifetime.
fn charEnd(s: []const u8, i: usize) ?usize {
    var j = i + 1;
    if (j >= s.len) return null;
    if (s[j] == '\\') {
        j += 1;
        if (j >= s.len) return null;
        if (s[j] == 'x') j += 3 else if (s[j] == 'u' and j + 1 < s.len and s[j + 1] == '{') {
            j += 2;
            while (j < s.len and (std.ascii.isHex(s[j]) or s[j] == '_')) j += 1;
            if (j == s.len or s[j] != '}') return null;
            j += 1;
        } else j += 1;
    } else {
        j += 1;
        while (j < s.len and s[j] & 0xc0 == 0x80) j += 1;
    }
    return if (j < s.len and s[j] == '\'') j + 1 else null;
}
fn token(k: Kind, i: usize, j: usize) !Token {
    if (j - i > std.math.maxInt(u29)) return error.TokenTooLong;
    return .{ .kind = k, .start = @intCast(i), .len = @intCast(j - i) };
}

pub fn lexScalar(a: Allocator, s: []const u8) ![]Token {
    if (s.len > std.math.maxInt(u32)) return error.SourceTooLarge;
    var list: std.ArrayList(Token) = .empty;
    errdefer list.deinit(a);
    var i: usize = 0;
    while (i < s.len) {
        const start = i;
        const c = s[i];
        i += 1;
        if (c == ' ' or (c >= 9 and c <= 13)) continue;
        if (c == '/' and i < s.len) {
            if (s[i] == '/') {
                while (i < s.len and s[i] != '\n') i += 1;
                continue;
            }
            if (s[i] == '*') {
                i += 1;
                var depth: usize = 1;
                while (i < s.len and depth > 0) {
                    if (std.mem.startsWith(u8, s[i..], "/*")) {
                        depth += 1;
                        i += 2;
                    } else if (std.mem.startsWith(u8, s[i..], "*/")) {
                        depth -= 1;
                        i += 2;
                    } else i += 1;
                }
                continue;
            }
        }
        const kind: Kind = blk: {
            if (c == '"') {
                while (i < s.len) {
                    const b = s[i];
                    i += 1;
                    if (b == '"') break;
                    if (b == '\\' and i < s.len) i += 1;
                }
                break :blk .string;
            }
            if (c == '\'') if (charEnd(s, start)) |j| {
                i = j;
                break :blk .char_lit;
            };
            if (c == 'r') if (rawEnd(s, start)) |j| {
                i = j;
                break :blk .raw_string;
            };
            if (!ident(c)) break :blk .punct;
            while (i < s.len and ident(s[i])) i += 1;
            break :blk if (std.ascii.isDigit(c)) .number else .ident;
        };
        try list.append(a, try token(kind, start, i));
    }
    return list.toOwnedSlice(a);
}

fn from(bit: usize) u64 {
    return all << @as(u6, @truncate(bit));
}
fn stringEnd(s: []const u8, start: usize) usize {
    var pos = start + 1;
    var carry = false;
    while (pos < s.len) : (pos += 64) {
        const v = load(s[pos..]);
        const ends = eq(v, '"') & ~escaped(eq(v, '\\'), &carry);
        if (ends != 0) return pos + @ctz(ends) + 1;
    }
    return s.len;
}
fn blockEnd(s: []const u8, start: usize) usize {
    var p = start;
    var depth: usize = 1;
    while (p < s.len) {
        const v = load(s[p..]);
        const slash = eq(v, '/');
        const star = eq(v, '*');
        var events = (slash & (star >> 1)) | (star & (slash >> 1));
        const step: usize = if ((slash | star) >> 63 != 0) 63 else 64;
        while (events != 0) {
            const bit = @ctz(events);
            if (s[p + bit] == '/') depth += 1 else depth -= 1;
            if (depth == 0) return p + bit + 2;
            events &= events - 1;
            events &= ~(@as(u64, 2) << @as(u6, @intCast(bit)));
            if (bit == 62) {
                p += 64;
                break;
            }
        } else p += step;
    }
    return s.len;
}

pub fn lexSimdInto(s: []const u8, out: []Token) ![]Token {
    return scan(s, out, 0, s.len);
}
// Char literals need lookahead beyond a newline to distinguish lifetimes.
fn scan(src: []const u8, out: []Token, origin: usize, limit: usize) ![]Token {
    if (src.len > std.math.maxInt(u32)) return error.SourceTooLarge;
    const s = src[0..limit];
    var n: usize = 0;
    var base: usize = 0;
    while (base < s.len) {
        const v = load(s[base..]);
        const m = Masks.init(v);
        var next = base + 64;
        inline for (.{ false, true }) |slow| {
            if ((m.special != 0) == slow) {
                var todo = (m.ident & ~(m.ident << 1)) | ~(m.ws | m.ident);
                const quotes = if (slow) eq(v, '"') else 0;
                const slash = if (slow) eq(v, '/') else 0;
                const tick = if (slow) m.special & ~(quotes | slash) else 0;
                var closes: u64 = 0;
                if (slow and quotes != 0 and (slash | tick) == 0) {
                    var carry = false;
                    const clean = quotes & ~escaped(eq(v, '\\'), &carry);
                    const inside = prefixXor(clean);
                    // Outside a string a backslash cannot escape an opening quote.
                    if (quotes & ~clean & ~inside == 0) {
                        closes = clean & ~inside;
                        todo = (todo & ~(inside | closes)) | (clean & inside);
                    }
                }
                while (todo != 0) {
                    const off: u6 = @intCast(@ctz(todo));
                    todo &= todo - 1;
                    const bit = @as(u64, 1) << off;
                    const i = base + off;
                    var j = i + 1;
                    const kind: ?Kind = blk: {
                        if (slow and m.special & bit != 0) {
                            if (slash & bit != 0 and j < s.len) {
                                if (s[j] == '/') {
                                    j = std.mem.findScalarPos(u8, s, j + 1, '\n') orelse s.len;
                                    break :blk null;
                                }
                                if (s[j] == '*') {
                                    j = blockEnd(s, j + 1);
                                    if (j == limit and limit < src.len) return error.Seam;
                                    break :blk null;
                                }
                            }
                            if (quotes & bit != 0) {
                                const ends = closes & from(off);
                                j = if (ends != 0) base + @ctz(ends) + 1 else stringEnd(s, i);
                                break :blk .string;
                            }
                            if (tick & bit != 0) if (charEnd(src, i)) |end| {
                                j = end;
                                break :blk .char_lit;
                            };
                        }
                        if (m.ident & bit == 0) break :blk .punct;
                        if (s[i] == 'r' and j < s.len and (s[j] == '"' or s[j] == '#')) if (rawEnd(s, i)) |end| {
                            j = end;
                            // Raw contents invalidate quote parity for the rest of this block.
                            if (!slow or (slash | tick) == 0) next = j;
                            break :blk .raw_string;
                        };
                        j = base + @ctz(~m.ident & from(off));
                        if (j == base + 64) while (j < s.len and ident(s[j])) {
                            j += 1;
                        };
                        break :blk if (std.ascii.isDigit(s[i])) .number else .ident;
                    };
                    if (kind) |k| {
                        if (n == out.len) return error.NoSpaceLeft;
                        if (j >= limit and limit < src.len) return error.Seam;
                        out[n] = try token(k, origin + i, origin + j);
                        n += 1;
                    }
                    if (j >= next) {
                        next = j;
                        break;
                    }
                    if (slow and (m.special & bit != 0 or kind == .raw_string)) todo &= from(j - base);
                }
            }
        }
        base = next;
    }
    return out[0..n];
}

pub fn lexSimd(a: Allocator, s: []const u8) ![]Token {
    const buf = try a.alloc(Token, s.len);
    errdefer a.free(buf);
    const used = try lexSimdInto(s, buf);
    return a.realloc(buf, used.len);
}

const Job = struct {
    src: []const u8,
    out: []Token,
    origin: usize,
    limit: usize,
    result: anyerror![]Token = undefined,
    fn run(j: *Job) void {
        j.result = scan(j.src, j.out, j.origin, j.limit);
    }
};

/// Keep at a stable address between init and deinit. One caller at a time.
pub const ParallelLexer = struct {
    io: std.Io.Threaded = undefined,
    workers: [17]std.Thread = undefined,
    jobs: [18]Job = undefined,
    targets: [18]usize = @splat(0),
    offsets: [18]usize = @splat(0),
    previous: ?usize = null,
    count: usize = 0,
    epoch: std.atomic.Value(u32) = .init(0),
    remaining: std.atomic.Value(u32) = .init(0),
    stop: bool = false,

    pub fn init(self: *ParallelLexer, threads: usize) !void {
        self.* = .{ .io = std.Io.Threaded.init(std.heap.page_allocator, .{}) };
        errdefer self.deinit();
        while (self.count < @min(17, threads -| 1)) : (self.count += 1)
            self.workers[self.count] = try std.Thread.spawn(.{}, worker, .{ self, self.count });
    }
    fn publish(self: *ParallelLexer) void {
        _ = self.epoch.fetchAdd(1, .release);
        self.io.io().futexWake(u32, &self.epoch.raw, 17);
    }
    pub fn deinit(self: *ParallelLexer) void {
        self.stop = true;
        self.publish();
        for (self.workers[0..self.count]) |w| w.join();
        self.io.deinit();
    }
    fn worker(self: *ParallelLexer, index: usize) void {
        var seen: u32 = 0;
        while (true) {
            const current = self.epoch.load(.acquire);
            if (current == seen) {
                self.io.io().futexWaitUncancelable(u32, &self.epoch.raw, seen);
                continue;
            }
            seen = current;
            if (self.stop) return;
            self.jobs[index].run();
            _ = self.remaining.fetchSub(1, .acq_rel);
        }
    }
    /// Reserve one token per source byte. Previous counts predict disjoint
    /// output ranges only. On overflow retry with byte-sized partitions.
    pub fn lex(self: *ParallelLexer, s: []const u8, out: []Token) ![]Token {
        if (s.len > std.math.maxInt(u32)) return error.SourceTooLarge;
        if (out.len < s.len) return error.NoSpaceLeft;
        const n = self.count + 1;
        var warm = self.previous == s.len;
        if (!warm) for (0..n) |i| {
            self.targets[i] = s.len * (i + 1) / n;
        };
        self.previous = null;
        var retried = false;
        while (true) {
            var start: usize = 0;
            for (self.jobs[0..n], 0..) |*job, i| {
                const target = self.targets[i];
                const end = if (i + 1 == n) s.len else if (target < start) start else if (std.mem.findScalarPos(u8, s, target, '\n')) |p| p + 1 else s.len;
                const lo = if (warm) self.offsets[i] else start;
                const hi = if (warm and i + 1 < n) self.offsets[i + 1] else if (warm) s.len else end;
                job.* = .{ .src = s[start..], .origin = start, .limit = end - start, .out = out[lo..hi] };
                start = end;
            }
            self.remaining.store(@intCast(self.count), .monotonic);
            self.publish();
            self.jobs[self.count].run();
            while (self.remaining.load(.acquire) != 0) std.atomic.spinLoopHint();
            // Shift only ambiguous cuts one line. A longer open construct
            // gets a full sequential scan instead of unbounded retries.
            var retry = false;
            for (self.jobs[0..n], 0..) |job, i| {
                if (job.result) |_| {} else |err| switch (err) {
                    error.Seam => {
                        self.targets[i] = job.origin + job.limit;
                        retry = true;
                    },
                    error.NoSpaceLeft => if (warm) {
                        retry = true;
                    } else return err,
                    else => return err,
                }
            }
            if (retry) {
                if (retried) return lexSimdInto(s, out);
                retried = true;
                warm = false;
                continue;
            }
            var used: usize = 0;
            for (self.jobs[0..n], 0..) |job, i| {
                const tokens = try job.result;
                self.offsets[i] = used;
                if (tokens.ptr != out[used..].ptr) std.mem.copyForwards(Token, out[used..], tokens);
                used += tokens.len;
            }
            self.previous = s.len;
            return out[0..used];
        }
    }
};
pub fn lexParallel(a: Allocator, s: []const u8, threads: usize) ![]Token {
    if (threads <= 1) return lexSimd(a, s);
    if (s.len > std.math.maxInt(u32)) return error.SourceTooLarge;
    var pool: ParallelLexer = .{};
    try pool.init(threads);
    defer pool.deinit();
    const buf = try a.alloc(Token, s.len);
    errdefer a.free(buf);
    const used = try pool.lex(s, buf);
    return a.realloc(buf, used.len);
}
