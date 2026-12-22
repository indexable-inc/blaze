//! Parts of a heap image that few programs read. They are packed in the file, and the first reader unpacks them into
//! an address that was theirs since they were packed, so a reader allocates nothing and cannot fail.
//!
//! Numbers are packed by lanes: the first word of every element, then the second. A word takes 0, 1, 2 or 4 bytes, and a
//! lane holds the words or something shorter that gives them back. Bytes are packed by their repetitions. Equal
//! runs of all parts are stored once: a macro called for twelve types writes twelve times nearly the same.
const std = @import("std");
const A = std.mem.Allocator;
pub const Error = A.Error || error{ImageTooLarge};
const List = std.ArrayList;

/// Where the packed bytes of the open image are mapped, and where they are unpacked to.
pub const packs: usize = 0x2080_0000_0000;
pub const rooms: usize = 0x2100_0000_0000;
/// Every part starts at a multiple of this.
pub const alignment = 16;

const awake = 0;
const asleep = 1;
const waking = 2;

pub const Nap = struct {
    state: std.atomic.Value(u32) = .init(awake),
    /// One more than the offset of the packed bytes. Zero for what was never in an image.
    pack: u32 = 0,

    pub fn of(offset: u32) Nap {
        return .{ .state = .init(asleep), .pack = offset + 1 };
    }

    /// Unpacks to `to` what sleeps. `after` completes it, before anybody sees it.
    pub inline fn wake(n: *const Nap, to: *const anyopaque, comptime after: ?fn (*anyopaque) void) void {
        if (n.state.load(.acquire) != awake) rouse(@constCast(n), @ptrCast(@constCast(to)), after);
    }

    noinline fn rouse(n: *Nap, to: [*]u8, comptime after: ?fn (*anyopaque) void) void {
        while (n.state.cmpxchgWeak(asleep, waking, .acquire, .acquire)) |found| {
            if (found == awake) return;
            // Another thread is at it, for microseconds.
            if (found == waking) std.Thread.yield() catch std.atomic.spinLoopHint();
        }
        unpack(@as([*]const u8, @ptrFromInt(packs)), n.pack - 1, to);
        if (after) |f| f(to);
        n.state.store(awake, .release);
    }
};

/// What a slice or a pointer leads to, as a part that sleeps. All that lies behind it belongs to it alone: another
/// pointer to the same gets a copy. Once it was in an image it must not change.
///
/// `pub const derived = .{"field"}` in the element of a pointer names slices that the pack leaves out, and
/// `pub fn derive(self: *T) void` fills them from the rest.
pub fn Asleep(comptime T: type) type {
    return struct {
        const Self = @This();
        pub const Held = T;
        value: T,
        nap: Nap = .{},

        pub inline fn get(s: *const Self) T {
            const p = @typeInfo(T).pointer;
            s.nap.wake(if (p.size == .slice) @ptrCast(s.value.ptr) else @ptrCast(s.value), comptime if (p.size == .one and @typeInfo(p.child) == .@"struct" and @hasDecl(p.child, "derive")) struct {
                fn after(x: *anyopaque) void {
                    p.child.derive(@ptrCast(@alignCast(x)));
                }
            }.after else null);
            return s.value;
        }
    };
}

/// `n` elements of `stride` bytes at `at`, in the order of `at`, and none is empty. Stride 0 leaves out `n` bytes, which stay zeros.
pub const Run = struct { at: u32, n: u32, stride: u32 };

/// Parts that one thread packed. `Packer` puts the drafts together.
pub const Draft = struct {
    a: A,
    /// The heads of all parts, then their streams, each list with the end of every piece.
    heads: List(u8) = .empty,
    stream: List(u8) = .empty,
    ends: List(u32) = .empty,
    parts: List(Part) = .empty,
    matches: [1 << 12]u32 = undefined,

    const Part = struct { size: u32, head: u32, streams: u32 };

    /// `raw` is what `runs` describe. Its words at `links` are offsets in it that stand for addresses.
    pub fn add(p: *Draft, raw: []const u8, runs: []const Run, links: []const u32) Error!void {
        try number(p.a, &p.heads, runs.len);
        var end: u32 = 0;
        for (runs) |r| {
            for ([_]u32{ r.at - end, r.n, r.stride }) |x| try number(p.a, &p.heads, x);
            end = r.at + r.n * @max(1, r.stride);
        }
        for (runs) |r| if (r.stride != 0) {
            const from = raw[r.at..][0 .. r.n * r.stride];
            const s = shape(r);
            if (s.lanes == 0) try p.repeats(from) else for (0..s.lanes) |x| try p.lane(from, s.n, s.lanes, x);
            try p.close();
        };
        try number(p.a, &p.heads, links.len);
        if (links.len != 0) {
            try p.lane(std.mem.sliceAsBytes(links), links.len, 1, 0);
            try p.close();
        }
        try p.parts.append(p.a, .{ .size = try narrow(raw.len), .head = try narrow(p.heads.items.len), .streams = @intCast(p.ends.items.len) });
    }

    fn close(p: *Draft) Error!void {
        try p.ends.append(p.a, try narrow(p.stream.items.len));
    }

    fn lane(p: *Draft, from: []const u8, n: usize, lanes: usize, at: usize) Error!void {
        const stride = lanes * 4;
        var sizes: [4]usize = @splat(0);
        var all: [4]u32 = @splat(0);
        var long: [4]usize = @splat(0);
        var last: u32 = 0;
        var same = true;
        const first = std.mem.readInt(u32, from[at * 4 ..][0..4], .little);
        for (0..n) |i| {
            const v = std.mem.readInt(u32, from[i * stride + at * 4 ..][0..4], .little);
            inline for (&sizes, 0..) |*size, mode| {
                const x = shown(mode, v, last);
                const c = code(x);
                size.* += lengths[c];
                long[mode] += @intFromBool(c == 3);
                all[mode] |= x;
            }
            same = same and v == first;
            last = v;
        }
        if (same) {
            try p.stream.append(p.a, constant);
            return p.stream.appendSlice(p.a, std.mem.asBytes(&first));
        }
        for (&sizes, all, long) |*size, x, m| if (x < 1 << 24) {
            size.* -= m;
        };
        const mode = std.mem.findMin(usize, &sizes);
        switch (mode) {
            inline 0...3 => |m| try p.words(from, n, stride, at, m, all[m] < 1 << 24),
            else => unreachable,
        }
    }

    fn words(p: *Draft, from: []const u8, n: usize, stride: usize, at: usize, comptime mode: u8, short: bool) Error!void {
        try p.stream.append(p.a, mode | @as(u8, if (short) three else 0));
        const codes = p.stream.items.len;
        try p.stream.appendNTimes(p.a, 0, (n + 3) / 4);
        try p.stream.ensureUnusedCapacity(p.a, 4 * n + 4);
        var last: u32 = 0;
        for (0..n) |i| {
            const v = std.mem.readInt(u32, from[i * stride + at * 4 ..][0..4], .little);
            const x = shown(mode, v, last);
            last = v;
            const c = code(x);
            p.stream.items[codes + i / 4] |= @as(u8, c) << @intCast((i % 4) * 2);
            p.stream.unusedCapacitySlice()[0..4].* = std.mem.toBytes(x);
            p.stream.items.len += if (c == 3 and short) 3 else lengths[c];
        }
    }

    /// As LZ4 does it, except that the whole length of a copy precedes its distance.
    fn repeats(p: *Draft, from: []const u8) !void {
        try p.stream.append(p.a, repeated);
        const start = p.stream.items.len;
        var literal: usize = 0;
        var i: usize = 0;
        @memset(&p.matches, 0);
        // The last bytes are literals, so that a copy may write past its end.
        while (i + 12 < from.len) {
            const here = std.mem.readInt(u32, from[i..][0..4], .little);
            const slot = &p.matches[(here *% 2654435761) >> 20];
            const before = slot.*;
            slot.* = @intCast(i + 1);
            if (before == 0 or i + 1 - before > 65535 or std.mem.readInt(u32, from[before - 1 ..][0..4], .little) != here) {
                i += 1 + (i - literal >> 6);
                continue;
            }
            var n: usize = 4;
            while (i + n + 5 < from.len and from[before - 1 + n] == from[i + n]) n += 1;
            try p.sequence(from[literal..i], n - 4);
            try p.stream.appendSlice(p.a, std.mem.asBytes(&@as(u16, @intCast(i + 1 - before))));
            i += n;
            literal = i;
        }
        try p.sequence(from[literal..], 0);
        if (p.stream.items.len - start < from.len - from.len / 8) return;
        p.stream.items[start - 1] = plain;
        p.stream.items.len = start;
        try p.stream.appendSlice(p.a, from);
    }

    fn sequence(p: *Draft, literals: []const u8, more: usize) !void {
        try p.stream.append(p.a, @as(u8, @intCast(@min(literals.len, 15))) << 4 | @as(u8, @intCast(@min(more, 15))));
        try p.extend(literals.len);
        try p.stream.appendSlice(p.a, literals);
        try p.extend(more);
    }

    fn extend(p: *Draft, n: usize) !void {
        if (n < 15) return;
        try p.stream.appendNTimes(p.a, 255, (n - 15) / 255);
        try p.stream.append(p.a, @intCast((n - 15) % 255));
    }
};

fn narrow(n: usize) Error!u32 {
    return std.math.cast(u32, n) orelse error.ImageTooLarge;
}

fn number(a: A, to: *List(u8), value: usize) Error!void {
    var v = value;
    while (v >= 128) : (v >>= 7) try to.append(a, @as(u8, @truncate(v)) | 128);
    try to.append(a, @intCast(v));
}

/// Packed parts, one after the other. A stream of `least` bytes or more is stored once.
pub const Packer = struct {
    a: A,
    bytes: List(u8) = .empty,
    /// Where `bytes` will lie, after the packs of an earlier image.
    start: u32 = 0,
    /// By hash. Two streams with one hash are compared.
    known: std.AutoHashMapUnmanaged(u64, struct { at: u32, len: u32 }) = .empty,

    const least = 24;

    /// Where the next part of `d` is after this.
    pub const Cursor = struct { part: usize = 0, head: usize = 0, stream: usize = 0, from: usize = 0 };
    pub const Added = struct { at: u32, size: u32 };

    /// Adds the next part of `d`. Null after the last one.
    pub fn next(p: *Packer, d: *const Draft, c: *Cursor) Error!?Added {
        if (c.part == d.parts.items.len) return null;
        const part = d.parts.items[c.part];
        c.part += 1;
        const at = try narrow(p.start + p.bytes.items.len);
        try p.bytes.appendSlice(p.a, d.heads.items[c.head..part.head]);
        c.head = part.head;
        while (c.stream < part.streams) : (c.stream += 1) {
            const end = d.ends.items[c.stream];
            try p.emit(d.stream.items[c.from..end]);
            c.from = end;
        }
        return .{ .at = at, .size = part.size };
    }

    fn emit(p: *Packer, s: []const u8) Error!void {
        if (s.len >= least) {
            const e = try p.known.getOrPut(p.a, std.hash.XxHash3.hash(0, s));
            if (e.found_existing) {
                const old = e.value_ptr.*;
                if (std.mem.eql(u8, s, p.bytes.items[old.at..][0..old.len])) return number(p.a, &p.bytes, @as(usize, p.start + old.at) << 1 | 1);
            }
            try number(p.a, &p.bytes, s.len << 1);
            e.value_ptr.* = .{ .at = try narrow(p.bytes.items.len), .len = @intCast(s.len) };
        } else try number(p.a, &p.bytes, s.len << 1);
        try p.bytes.appendSlice(p.a, s);
    }
};

/// What a lane holds for each word.
const plain = 0;
/// The difference to the one before.
const differences = 1;
/// The same, less one, for what counts up.
const steps = 2;
/// One more, for ids whose `none` is the largest number.
const nexts = 3;
const constant = 4;
const repeated = 5;
/// Added to the first four when code 3 stands for three bytes.
const three = 8;
const lengths = [4]u8{ 0, 1, 2, 4 };

fn code(v: u32) u2 {
    return if (v == 0) 0 else if (v < 1 << 8) 1 else if (v < 1 << 16) 2 else 3;
}

inline fn shown(comptime mode: u8, v: u32, last: u32) u32 {
    return switch (mode) {
        plain => v,
        nexts => v +% 1,
        differences, steps => {
            const d: i32 = @bitCast(v -% last -% @intFromBool(mode == steps));
            return @bitCast((d << 1) ^ (d >> 31));
        },
        else => comptime unreachable,
    };
}

/// A few elements are packed as one lane, because every lane has a head.
fn shape(r: Run) struct { lanes: usize, n: usize } {
    if (r.stride % 4 != 0) return .{ .lanes = 0, .n = 0 };
    if (r.n < 8) return .{ .lanes = 1, .n = r.n * r.stride / 4 };
    return .{ .lanes = r.stride / 4, .n = r.n };
}

const Words = struct {
    mode: u8,
    codes: [*]const u8,
    from: [*]const u8,
    last: u32 = 0,

    inline fn next(w: *Words, comptime mode: u8, i: usize) u32 {
        if (mode == constant) return std.mem.readInt(u32, w.from[0..4], .little);
        const c: u2 = @truncate(w.codes[i / 4] >> @intCast((i % 4) * 2));
        const longest = if (mode & three != 0) 3 else 4;
        const size: usize = ([4]u8{ 0, 1, 2, longest })[c];
        const mask = ([4]u32{ 0, 0xff, 0xffff, if (mode & three != 0) 0xff_ffff else 0xffff_ffff })[c];
        const v = std.mem.readInt(u32, w.from[0..4], .little) & mask;
        w.from += size;
        switch (mode & ~@as(u8, three)) {
            plain => return v,
            nexts => return v -% 1,
            differences, steps => {
                w.last +%= ((v >> 1) ^ (0 -% (v & 1))) +% @intFromBool(mode & ~@as(u8, three) == steps);
                return w.last;
            },
            else => comptime unreachable,
        }
    }
};

const Reader = struct {
    p: [*]const u8,

    fn number(r: *Reader) usize {
        var out: usize = 0;
        var shift: u6 = 0;
        while (true) : (shift += 7) {
            const b = r.p[0];
            r.p += 1;
            out |= @as(usize, b & 127) << shift;
            if (b < 128) return out;
        }
    }

    fn stream(r: *Reader, base: [*]const u8) Reader {
        const v = r.number();
        if (v & 1 != 0) return .{ .p = base + (v >> 1) };
        defer r.p += v >> 1;
        return .{ .p = r.p };
    }

    fn words(r: *Reader, n: usize) Words {
        const mode = r.p[0];
        return .{ .mode = mode, .codes = r.p + 1, .from = r.p + 1 + if (mode == constant) 0 else (n + 3) / 4 };
    }

    fn lane(r: *Reader, to: [*]u8, n: usize, stride: usize) void {
        var w = r.words(n);
        switch (w.mode) {
            inline 0...4, 8...11 => |mode| for (0..n) |i| std.mem.writeInt(u32, to[i * stride ..][0..4], w.next(mode, i), .little),
            else => unreachable,
        }
        r.p = if (w.mode == constant) w.from + 4 else w.from;
    }

    fn length(r: *Reader, first: usize) usize {
        if (first < 15) return first;
        var n = first;
        while (true) {
            const b = r.p[0];
            r.p += 1;
            n += b;
            if (b < 255) return n;
        }
    }

    fn repeats(r: *Reader, to: []u8) void {
        const mode = r.p[0];
        r.p += 1;
        if (mode == plain) return @memcpy(to, r.p[0..to.len]);
        var i: usize = 0;
        while (true) {
            const token = r.p[0];
            r.p += 1;
            const n = r.length(token >> 4);
            @memcpy(to[i..][0..n], r.p[0..n]);
            r.p += n;
            i += n;
            // The last sequence has no copy.
            if (i == to.len) return;
            const more = r.length(token & 15) + 4;
            const back = std.mem.readInt(u16, r.p[0..2], .little);
            r.p += 2;
            if (back >= more) @memcpy(to[i..][0..more], to[i - back ..][0..more]) else for (i..i + more) |j| {
                to[j] = to[j - back];
            }
            i += more;
        }
    }
};

/// `base` holds all packs, with a few bytes after them. `to` is zeros.
fn unpack(base: [*]const u8, at: u32, to: [*]u8) void {
    var head: Reader = .{ .p = base + at };
    var body = head;
    const n = body.number();
    for (0..3 * n) |_| _ = body.number();
    const links = body.number();
    _ = head.number();
    var end: usize = 0;
    for (0..n) |_| {
        const start = end + head.number();
        const r: Run = .{ .at = 0, .n = @intCast(head.number()), .stride = @intCast(head.number()) };
        end = start + @as(usize, r.n) * @max(1, r.stride);
        if (r.stride == 0) continue;
        var s = body.stream(base);
        const how = shape(r);
        if (how.lanes == 0) s.repeats(to[start..end]) else for (0..how.lanes) |lane| s.lane(to + start + lane * 4, how.n, how.lanes * 4);
    }
    if (links == 0) return;
    var s = body.stream(base);
    var w = s.words(links);
    switch (w.mode) {
        inline 0...4, 8...11 => |mode| for (0..links) |i| {
            const link: *usize = @ptrCast(@alignCast(to + w.next(mode, i)));
            link.* += @intFromPtr(to);
        },
        else => unreachable,
    }
}

test "store.asleep a part is the same after it was packed" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var random = std.Random.DefaultPrng.init(7);
    const r = random.random();
    // Another image's packs lie before these.
    var p: Packer = .{ .a = a, .start = 5 };
    var drafts: [2]Draft = @splat(.{ .a = a });
    const Part = struct { raw: []const u8, links: []const u32 };
    var parts: List(Part) = .empty;
    for (0..300) |round| {
        var raw: List(u8) = .empty;
        var runs: List(Run) = .empty;
        for (0..r.uintLessThan(usize, 6)) |_| {
            const stride = ([_]u32{ 0, 1, 2, 4, 8, 12, 28 })[r.uintLessThan(usize, 7)];
            const n: u32 = if (round % 50 == 49) 70_000 else r.intRangeLessThan(u32, 1, 90);
            const gap = r.uintLessThan(u32, 3) * 8 + @as(u32, @intCast(std.mem.alignForward(usize, raw.items.len, 8) - raw.items.len));
            try raw.appendNTimes(a, 0, gap);
            try runs.append(a, .{ .at = @intCast(raw.items.len), .n = n, .stride = stride });
            const kind = r.uintLessThan(u8, 4);
            for (0..n * @max(1, stride)) |i| try raw.append(a, if (stride == 0) 0 else switch (kind) {
                0 => r.int(u8),
                1 => 9,
                2 => @truncate(i / 5 % 40),
                else => if (i % 4 == 0) r.int(u8) else 0,
            });
        }
        var links: List(u32) = .empty;
        try raw.appendNTimes(a, 0, std.mem.alignForward(usize, raw.items.len, 8) - raw.items.len);
        const first: u32 = @intCast(raw.items.len);
        for (0..round % 3 * (round % 3)) |i| {
            try links.append(a, @intCast(raw.items.len));
            try raw.appendSlice(a, std.mem.asBytes(&@as(u64, i * 8)));
        }
        if (links.items.len != 0) try runs.append(a, .{ .at = first, .n = @intCast(links.items.len), .stride = 8 });
        for (&drafts) |*d| try d.add(raw.items, runs.items, links.items);
        try parts.append(a, .{ .raw = raw.items, .links = links.items });
    }
    var at: [2][300]u32 = undefined;
    var sizes: [2]usize = undefined;
    for (&drafts, &at, &sizes) |*d, *list, *size| {
        const before = p.bytes.items.len;
        var c: Packer.Cursor = .{};
        for (list, parts.items) |*x, part| {
            const added = (try p.next(d, &c)).?;
            try t.expectEqual(part.raw.len, added.size);
            x.* = added.at;
        }
        try t.expectEqual(null, try p.next(d, &c));
        size.* = p.bytes.items.len - before;
    }
    // Equal parts share their streams.
    try t.expect(sizes[1] < sizes[0] / 4);
    try p.bytes.appendNTimes(a, 0, 8);
    const base = p.bytes.items.ptr - p.start;
    for (at) |list| for (parts.items, list) |part, where| {
        const to = try a.alignedAlloc(u8, .@"16", part.raw.len);
        @memset(to, 0);
        unpack(base, where, to.ptr);
        for (part.links) |link| @as(*usize, @ptrCast(@alignCast(to.ptr + link))).* -= @intFromPtr(to.ptr);
        try t.expectEqualSlices(u8, part.raw, to);
    };
}
