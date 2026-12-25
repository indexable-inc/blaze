//! One file: two head slots, then frames chained by digest. The valid head
//! with the greater end governs, and bytes past its end mean nothing.
//!
//! Power cuts: a commit writes its frame past the end, orders that before
//! everything later, then writes the slot that does not govern. So a cut
//! leaves the old head or the new one, and either names whole frames. The
//! head and the log cannot part, being one inode. A commit may be lost (the
//! index is rebuildable) but never damages an earlier one. `Plan` is the
//! whole protocol, and the test below cuts it at every point.
const std = @import("std");
const Io = std.Io;
const A = std.mem.Allocator;
const mem = std.mem;
const Id = [32]u8;
const Hash = std.crypto.hash.Blake3;
pub const Change = extern struct { key: Id, id: Id };
pub const log = "manifest.log";
const magic = "BLPD0300";
/// Apart, so a torn write of one cannot reach the other on any sector size.
const slot_stride = 4096;
const frames_start = 2 * slot_stride;

const Head = struct {
    end: u64 = frames_start,
    chain: Id = @splat(0),
    /// Where the next head goes: never the slot that governs now.
    next_slot: u1 = 0,

    const size = 80;

    fn encode(h: Head) [size]u8 {
        var f: [size]u8 = undefined;
        f[0..8].* = magic.*;
        mem.writeInt(u64, f[8..16], h.end, .little);
        f[16..48].* = h.chain;
        f[48..80].* = digest(f[0..48], "");
        return f;
    }

    fn decode(f: *const [size]u8) ?Head {
        if (!mem.eql(u8, f[0..8], magic) or !mem.eql(u8, f[48..80], &digest(f[0..48], ""))) return null;
        return .{ .end = mem.readInt(u64, f[8..16], .little), .chain = f[16..48].* };
    }

    /// One unreadable slot is a cut commit. Two were both once written, so
    /// that is damage, not a cut.
    fn read(io: Io, file: Io.File) !Head {
        var best: ?Head = null;
        var damaged: usize = 0;
        for (0..2) |i| {
            var f: [size]u8 = @splat(0);
            _ = try file.readPositionalAll(io, &f, i * slot_stride);
            if (decode(&f)) |h| {
                if (best == null or h.end > best.?.end) {
                    best = .{ .end = h.end, .chain = h.chain, .next_slot = @intCast(1 - i) };
                }
            } else if (!mem.allEqual(u8, &f, 0)) damaged += 1;
        }
        if (damaged == 2) return error.CorruptLog;
        return best orelse .{};
    }
};

/// The writes of one commit. `frame` must be ordered before `head`.
const Plan = struct {
    frame: []const u8,
    frame_at: u64,
    head: [Head.size]u8,
    head_at: u64,

    fn init(old: Head, frame: []const u8) Plan {
        const new: Head = .{ .end = old.end + frame.len, .chain = frame[48..80].* };
        return .{
            .frame = frame,
            .frame_at = old.end,
            .head = new.encode(),
            .head_at = @as(u64, old.next_slot) * slot_stride,
        };
    }

    fn run(p: *const Plan, io: Io, file: Io.File) !void {
        try file.writePositionalAll(io, p.frame, p.frame_at);
        try publication.order(io, file);
        // The next commit's ordering covers this write before it touches
        // the other slot, so two heads are never in flight together.
        try file.writePositionalAll(io, &p.head, p.head_at);
    }
};
const publication = @import("publication.zig");

fn digest(x: []const u8, y: []const u8) Id {
    var hash = Hash.init(.{});
    hash.update(x);
    hash.update(y);
    var id: Id = undefined;
    hash.final(&id);
    return id;
}

fn replay(a: A, io: Io, file: Io.File, keys: []const Id, results: []?Id) !Head {
    const governs = try Head.read(io, file);
    const limit = governs.end;
    if (limit < frames_start) return error.CorruptLog;
    if (limit == frames_start) return governs;
    if (try file.length(io) < limit) return error.CorruptLog;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var routing: ?Routing = null;
    var s: Head = .{ .next_slot = governs.next_slot };
    // The caller holds the inode lock through replay. Map only the
    // committed prefix and verify the entire chain before returning.
    const os_fast = @import("../fast/os_fast.zig");
    const mapping = try os_fast.mapReadOnly(file, io, @intCast(limit));
    defer os_fast.releaseMapping(mapping);
    while (limit - s.end >= 80) {
        const frame = mapping[@intCast(s.end)..];
        const f = frame[0..80];
        const n = mem.readInt(u32, f[8..12], .little);
        if (!mem.eql(u8, f[0..8], magic) or n == 0 or !mem.eql(u8, f[16..48], &s.chain)) return error.CorruptLog;
        const length = mem.readInt(u32, f[12..16], .little);
        const size = @as(u64, length) + 80;
        if (length < @as(u64, n) * 64 + 8) return error.CorruptLog;
        if (size > limit - s.end) return error.CorruptLog;
        const bytes = frame[80..][0..length];
        s.chain = digest(f[0..48], bytes);
        if (!mem.eql(u8, &s.chain, f[48..80])) return error.CorruptLog;
        const page = try Page.load(bytes, n);
        if (keys.len > page.rows.len) {
            if (routing == null) routing = try Routing.build(arena.allocator(), keys);
            for (page.rows) |row| routing.?.route(row, keys, results);
        } else {
            for (keys, results) |key, *value| {
                if (page.get(key)) |id| value.* = id;
            }
        }
        s.end += size;
    }
    if (s.end != limit or !mem.eql(u8, &s.chain, &governs.chain)) return error.CorruptLog;
    return s;
}

pub fn lookup(a: A, io: Io, dir: Io.Dir, key: Id) !?Id {
    var result: [1]?Id = undefined;
    try lookupMany(a, io, dir, &.{key}, &result);
    return result[0];
}

pub fn lookupMany(a: A, io: Io, dir: Io.Dir, keys: []const Id, results: []?Id) !void {
    if (keys.len != results.len) return error.LengthMismatch;
    @memset(results, null);
    errdefer @memset(results, null);
    if (keys.len == 0) return;
    const file = dir.openFile(io, log, .{ .lock = .shared }) catch |err| switch (err) {
        error.FileNotFound => return,
        else => return err,
    };
    defer file.close(io);
    _ = try replay(a, io, file, keys, results);
}

pub fn insert(a: A, io: Io, dir: Io.Dir, change: Change) !void {
    try insertMany(a, io, dir, &.{change});
}

pub fn insertMany(a: A, io: Io, dir: Io.Dir, changes: []const Change) !void {
    _ = try publish(a, io, dir, changes, true);
}

pub fn commit(a: A, io: Io, dir: Io.Dir, changes: []const Change) !usize {
    return publish(a, io, dir, changes, false);
}

fn publish(a: A, io: Io, dir: Io.Dir, changes: []const Change, immutable: bool) !usize {
    const file = try dir.createFile(io, log, .{ .read = true, .truncate = false, .lock = .exclusive });
    defer file.close(io);
    const keys = try a.alloc(Id, changes.len);
    defer a.free(keys);
    for (changes, keys) |row, *key| key.* = row.key;
    const results = try a.alloc(?Id, changes.len);
    defer a.free(results);
    @memset(results, null);
    const s = try replay(a, io, file, keys, results);
    var seen: std.AutoHashMapUnmanaged(Id, void) = .empty;
    defer seen.deinit(a);
    var dirty: std.ArrayList(Change) = .empty;
    defer dirty.deinit(a);
    for (changes, results) |row, result| {
        if ((try seen.getOrPut(a, row.key)).found_existing) return error.DuplicateKey;
        if (result) |old| {
            if (mem.eql(u8, &old, &row.id)) continue;
            if (immutable) return error.KeyConflict;
        }
        try dirty.append(a, row);
    }
    if (dirty.items.len == 0) return 0;
    const frame = try frameOf(a, s.chain, dirty.items);
    defer a.free(frame);
    try Plan.init(s, frame).run(io, file);
    return dirty.items.len;
}

fn frameOf(a: A, chain: Id, rows: []const Change) ![]u8 {
    const bytes = try encode(a, rows);
    defer a.free(bytes);
    const f = try a.alloc(u8, 80 + bytes.len);
    errdefer a.free(f);
    f[0..8].* = magic.*;
    mem.writeInt(u32, f[8..12], std.math.cast(u32, rows.len) orelse return error.TooManyChanges, .little);
    mem.writeInt(u32, f[12..16], std.math.cast(u32, bytes.len) orelse return error.TooManyChanges, .little);
    f[16..48].* = chain;
    f[48..80].* = digest(f[0..48], bytes);
    @memcpy(f[80..], bytes);
    return f;
}

const compact = @import("compact_index.zig");
const Filter = compact.RibbonFilter(u8);

/// Use the natural prefix unless two distinct keys share it. The seed
/// disambiguates those keys within a frame. Never trust a projection alone.
fn project(seed: u32, key: Id) u64 {
    if (seed == 0) return mem.readInt(u64, key[0..8], .little);
    return std.hash.Wyhash.hash(seed, &key);
}

const Page = struct {
    seed: u32,
    filter: Filter,
    ptr: compact.PtrHash,
    rows: []const Change,

    fn load(bytes: []const u8, n: usize) !Page {
        const start = bytes.len - n * @sizeOf(Change);
        const len = mem.readInt(u32, bytes[4..8], .little);
        if (len > start - 8) return error.CorruptLog;
        const ptr = compact.PtrHash.load(bytes[8 + len .. start]) catch return error.CorruptLog;
        if (ptr.n != n) return error.CorruptLog;
        return .{
            .seed = mem.readInt(u32, bytes[0..4], .little),
            .filter = Filter.load(bytes[8 .. 8 + len]) catch return error.CorruptLog,
            .ptr = ptr,
            .rows = mem.bytesAsSlice(Change, bytes[start..]),
        };
    }

    fn get(self: Page, key: Id) ?Id {
        const k = project(self.seed, key);
        if (!self.filter.contains(k)) return null;
        const row = self.rows[self.ptr.lookup(k)];
        return if (mem.eql(u8, &row.key, &key)) row.id else null;
    }
};

fn encode(a: A, rows: []const Change) ![]u8 {
    const keys = try a.alloc(u64, rows.len);
    defer a.free(keys);
    var seen: std.AutoHashMapUnmanaged(u64, void) = .empty;
    defer seen.deinit(a);
    retry: for (0..16) |attempt| {
        const seed: u32 = @intCast(attempt);
        seen.clearRetainingCapacity();
        for (rows, keys) |row, *k| {
            k.* = project(seed, row.key);
            if ((try seen.getOrPut(a, k.*)).found_existing) continue :retry;
        }
        const ribbon = Filter.build(a, keys) catch |err| switch (err) {
            error.Singular => continue :retry,
            else => return err,
        };
        defer a.free(ribbon);
        const pilots = compact.PtrHash.build(a, keys) catch |err| switch (err) {
            error.PlacementFailed => continue :retry,
            else => return err,
        };
        defer a.free(pilots);
        const ptr = try compact.PtrHash.load(pilots);
        const start = 8 + ribbon.len + pilots.len;
        const bytes = try a.alloc(u8, start + rows.len * @sizeOf(Change));
        mem.writeInt(u32, bytes[0..4], seed, .little);
        mem.writeInt(u32, bytes[4..8], @intCast(ribbon.len), .little);
        @memcpy(bytes[8..][0..ribbon.len], ribbon);
        @memcpy(bytes[8 + ribbon.len .. start], pilots);
        const out = mem.bytesAsSlice(Change, bytes[start..]);
        for (keys, rows) |k, row| out[ptr.lookup(k)] = row;
        return bytes;
    }
    return error.PlacementFailed;
}

/// Built once per replay, only when scanning the frame is cheaper than
/// probing every request. Each prefix owns a run of original request slots.
const Routing = struct {
    order: []usize,
    starts: []usize,
    prefixes: []u64,
    model: compact.RePgm,

    fn less(keys: []const Id, i: usize, j: usize) bool {
        return project(0, keys[i]) < project(0, keys[j]);
    }

    fn build(arena: A, keys: []const Id) !Routing {
        const order = try arena.alloc(usize, keys.len);
        for (order, 0..) |*slot, i| slot.* = i;
        mem.sort(usize, order, keys, less);
        const starts = try arena.alloc(usize, keys.len + 1);
        const prefixes = try arena.alloc(u64, keys.len);
        var n: usize = 0;
        for (order, 0..) |slot, i| {
            const prefix = project(0, keys[slot]);
            if (n == 0 or prefixes[n - 1] != prefix) {
                starts[n] = i;
                prefixes[n] = prefix;
                n += 1;
            }
        }
        starts[n] = keys.len;
        const model = try compact.RePgm.load(try compact.RePgm.build(arena, prefixes[0..n], 8));
        return .{ .order = order, .starts = starts, .prefixes = prefixes[0..n], .model = model };
    }

    fn route(self: Routing, row: Change, keys: []const Id, results: []?Id) void {
        const i = self.model.lookup(self.prefixes, project(0, row.key)) orelse return;
        for (self.order[self.starts[i]..self.starts[i + 1]]) |slot| {
            if (mem.eql(u8, &row.key, &keys[slot])) results[slot] = row.id;
        }
    }
};

test "store journal batch routes duplicate and colliding prefixes" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const x: Id = @splat(1);
    var y = x;
    y[31] = 2;
    const z: Id = @splat(3);
    try insertMany(t.allocator, t.io, tmp.dir, &.{ .{ .key = x, .id = y }, .{ .key = y, .id = z } });
    var results: [4]?Id = undefined;
    try lookupMany(t.allocator, t.io, tmp.dir, &.{ y, x, z, y }, &results);
    try t.expectEqualDeep([4]?Id{ z, y, null, z }, results);
    try t.expectEqualDeep(@as(?Id, y), try lookup(t.allocator, t.io, tmp.dir, x));
}

test "store journal survives a power cut at every point of a commit" {
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const key: Id = @splat(7);
    // Commits 0 (creation), 1 and 2 use both slots and reuse the first.
    var cases: usize = 0;
    for (0..3) |commits| {
        try tmp.dir.writeFile(io, .{ .sub_path = log, .data = "" });
        for (0..commits) |i| {
            _ = try commit(t.allocator, io, tmp.dir, &.{.{ .key = key, .id = @splat(@intCast(i + 1)) }});
        }
        const before = try tmp.dir.readFileAlloc(io, log, t.allocator, .limited(1 << 20));
        defer t.allocator.free(before);
        const old: ?Id = if (commits == 0) null else @splat(@intCast(commits));
        const new: Id = @splat(@intCast(commits + 1));
        const head = blk: {
            const file = try tmp.dir.openFile(io, log, .{});
            defer file.close(io);
            break :blk try Head.read(io, file);
        };
        const frame = try frameOf(t.allocator, head.chain, &.{.{ .key = key, .id = new }});
        defer t.allocator.free(frame);
        const plan = Plan.init(head, frame);
        // Before the order point any part of the frame may be down, first
        // bytes or last. After it the frame is whole and the head may tear.
        for ([_]struct { bytes: []const u8, at: u64, ordered: bool }{
            .{ .bytes = plan.frame, .at = plan.frame_at, .ordered = false },
            .{ .bytes = &plan.head, .at = plan.head_at, .ordered = true },
        }) |w| {
            for (0..w.bytes.len + 1) |n| {
                for ([_]bool{ true, false }) |first| {
                    try tmp.dir.writeFile(io, .{ .sub_path = log, .data = before });
                    const file = try tmp.dir.openFile(io, log, .{ .mode = .read_write });
                    if (w.ordered) try file.writePositionalAll(io, plan.frame, plan.frame_at);
                    const from = if (first) 0 else w.bytes.len - n;
                    try file.writePositionalAll(io, w.bytes[from..][0..n], w.at + from);
                    file.close(io);
                    const expected: ?Id = if (w.ordered and n == w.bytes.len) new else old;
                    const got = try lookup(t.allocator, io, tmp.dir, key);
                    // Slot bytes can already match, so a short tear may be whole.
                    if (w.ordered and got != null and mem.eql(u8, &got.?, &new)) continue;
                    try t.expectEqualDeep(expected, got);
                    // And the next commit works on whatever the cut left.
                    if (n % 16 == 0) {
                        _ = try commit(t.allocator, io, tmp.dir, &.{.{ .key = key, .id = new }});
                        try t.expectEqualDeep(@as(?Id, new), try lookup(t.allocator, io, tmp.dir, key));
                    }
                    cases += 1;
                }
            }
        }
    }
    try t.expect(cases > 1000);
}

test "store journal I/O failures preserve the last committed value" {
    try publication.fail_io.check(replaceValue);
}

fn replaceValue(io: Io, failure: ?publication.fail_io.Failure) !void {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const old: Change = .{ .key = @splat(1), .id = @splat(2) };
    const new: Change = .{ .key = old.key, .id = @splat(3) };
    try insert(t.allocator, t.io, tmp.dir, old);
    const result = commit(t.allocator, io, tmp.dir, &.{new});
    if (failure) |f| {
        try t.expectError(f.err, result);
    } else {
        try t.expectEqual(1, try result);
    }
    const expected = if (failure == null) new.id else old.id;
    try t.expectEqual(expected, try lookup(t.allocator, t.io, tmp.dir, old.key) orelse return error.MissingValue);
}
