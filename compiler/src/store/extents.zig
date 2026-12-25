// Immutable Zig extents bundle. Publish by replacement only.
// Seal covers count, sorted directory, padding and blocks.
const std = @import("std");
const dense = @import("dense.zig");
const os_fast = @import("../fast/os_fast.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const Id = @import("../cas.zig").ContentId;
const B = []const u8;
const mem = std.mem;
const magic = "BZEX01Z1";
const fs_caps = @import("fs_caps.zig");
// Bundles can move between mounts. Only the common alignment is a wire invariant.
const min_alignment = 4096;
const Flags = packed struct(u64) { compressed: bool, reserved: u63 = 0 };
const Row = extern struct {
    id: Id,
    offset: u64,
    stored: u64,
    size: u64,
    flags: u64,

    fn less(_: void, l: Row, r: Row) bool {
        return mem.lessThan(u8, &l.id, &r.id);
    }
};
pub const Entry = struct {
    bytes: B,
    compress: bool = false,

    pub fn identify(entry: Entry) Identified {
        return .{ .entry = entry, .id = hash(entry.bytes) };
    }
};

/// The same identity selects the shard name and seals its directory row.
pub const Identified = struct {
    entry: Entry,
    id: Id,

    pub fn publish(self: Identified, a: A, io: Io, dir: Io.Dir) !void {
        const name = std.fmt.bytesToHex(self.id, .lower);
        try writeEntries(a, io, dir, &name, .{ .single = self });
    }
};
pub const hash = @import("../cas.zig").hashRaw;

pub fn write(a: A, io: Io, dir: Io.Dir, path: B, entries: []const Entry) !void {
    try writeEntries(a, io, dir, path, .{ .batch = entries });
}

const Entries = union(enum) { single: Identified, batch: []const Entry };

fn writeEntries(a: A, io: Io, dir: Io.Dir, path: B, entries: Entries) !void {
    var tmp = try dir.createFileAtomic(io, path, .{ .replace = true });
    defer tmp.deinit(io);
    // Probe the actual destination inode so a mount change cannot suppress sync.
    const strategy = fs_caps.strategyFor(fs_caps.probeHandle(tmp.file.handle));
    try writeWithStrategy(a, io, &tmp, entries, strategy);
}

fn writeWithStrategy(a: A, io: Io, tmp: *Io.File.Atomic, input: Entries, strategy: fs_caps.FsStrategy) !void {
    const count = switch (input) {
        .single => @as(usize, 1),
        .batch => |batch| batch.len,
    };
    const page: usize = strategy.preferred_io_align;
    const rows = try a.alloc(Row, count);
    defer a.free(rows);
    var buf: std.ArrayList(u8) = .empty;
    defer buf.deinit(a);
    const index = dense.bytes(rows);
    try buf.resize(a, 48 + index.len);
    @memcpy(buf.items[0..8], magic);
    mem.writeInt(u64, buf.items[40..48], count, .little);
    for (rows, 0..) |*row, i| {
        const item = switch (input) {
            .single => |one| one,
            .batch => |batch| batch[i].identify(),
        };
        const e = item.entry;
        const size = e.bytes.len;
        const start = buf.items.len;
        var stored: usize = 0;
        if (e.compress and !strategy.skip_userspace_compression and size >= 8 and size <= std.math.maxInt(u32)) {
            stored = compress(e.bytes, try buf.addManyAsSlice(a, size - 1)) orelse 0;
            buf.shrinkRetainingCapacity(start + stored);
        }
        const compressed = stored != 0;
        if (!compressed) {
            @memset(try buf.addManyAsSlice(a, -%start & (page - 1)), 0);
            try buf.appendSlice(a, e.bytes);
            stored = size;
        }
        row.* = .{
            .id = item.id,
            .offset = buf.items.len - stored,
            .stored = stored,
            .size = size,
            .flags = @bitCast(Flags{ .compressed = compressed }),
        };
    }
    mem.sortUnstable(Row, rows, {}, Row.less);
    for (rows, 0..) |row, i| if (i != 0 and !Row.less({}, rows[i - 1], row)) return error.DuplicateId;
    @memcpy(buf.items[48..][0..index.len], index);
    buf.items[8..40].* = hash(buf.items[40..]);
    try tmp.file.writeStreamingAll(io, buf.items);
    try @import("publication.zig").replace(io, tmp, !strategy.skip_fsync);
}

pub const Extent = struct {
    mapping: []align(std.heap.page_size_min) const u8,
    rows: []const Row,
    values: []B,
    arena: std.heap.ArenaAllocator,

    pub fn deinit(self: *Extent) void {
        os_fast.releaseMapping(self.mapping);
        self.arena.deinit();
        self.* = undefined;
    }

    /// Borrowed until deinit. Verification is paid once at open.
    pub fn lookup(self: *const Extent, id: Id) ?B {
        var lo: usize = 0;
        var hi = self.rows.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            switch (mem.order(u8, &self.rows[mid].id, &id)) {
                .eq => return self.values[mid],
                .lt => lo = mid + 1,
                .gt => hi = mid,
            }
        }
        return null;
    }
};

pub fn open(a: A, io: Io, dir: Io.Dir, path: B) !Extent {
    const file = try dir.openFile(io, path, .{});
    defer file.close(io);
    const len = try file.length(io);
    if (len < 48) {
        @branchHint(.unlikely);
        return error.Corrupt;
    }
    const b = try os_fast.mapReadOnly(file, io, len);
    errdefer os_fast.releaseMapping(b);
    if (!mem.eql(u8, b[0..8], magic) or !mem.eql(u8, b[8..40], &hash(b[40..]))) return error.Corrupt;
    const count = mem.readInt(u64, b[40..48], .little);
    if (count > (len - 48) / @sizeOf(Row)) return error.Corrupt;
    const end = 48 + count * @sizeOf(Row);
    const rows = mem.bytesAsSlice(Row, b[48..end]);
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    const values = try arena.allocator().alloc(B, count);
    for (rows, values, 0..) |row, *value, i| {
        const flags: Flags = @bitCast(row.flags);
        if (flags.reserved != 0 or
            (i > 0 and !Row.less({}, rows[i - 1], row)) or
            row.offset < end or
            row.offset > len or
            row.stored > len - row.offset)
        {
            return error.Corrupt;
        }
        const block = b[row.offset..][0..row.stored];
        if (flags.compressed) {
            if (row.size > std.math.maxInt(u32) or row.size <= row.stored or row.size / 256 > row.stored) {
                return error.Corrupt;
            }
            const out = try arena.allocator().alloc(u8, row.size);
            try decompress(block, out);
            value.* = out;
        } else {
            if (row.offset % min_alignment != 0 or row.size != row.stored) return error.Corrupt;
            value.* = block;
        }
        if (!mem.eql(u8, &row.id, &hash(value.*))) return error.Corrupt;
    }
    return .{ .mapping = b, .arena = arena, .rows = rows, .values = values };
}

test "store extents retain mount alignment and tmpfs bypasses compression" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const body: [1200]u8 = @splat(42);
    for ([_]fs_caps.FsKind{ .ext4, .apfs, .refs, .btrfs, .zfs, .tmpfs }) |kind| {
        const strategy = fs_caps.strategyFor(kind);
        var file = try tmp.dir.createFileAtomic(t.io, "pack", .{ .replace = true });
        defer file.deinit(t.io);
        try writeWithStrategy(
            t.allocator,
            t.io,
            &file,
            .{ .batch = &.{.{ .bytes = &body, .compress = kind == .tmpfs }} },
            strategy,
        );
        var pack = try open(t.allocator, t.io, tmp.dir, "pack");
        defer pack.deinit();
        try t.expectEqual(@as(u64, strategy.preferred_io_align), pack.rows[0].offset);
        try t.expectEqual(0, pack.rows[0].flags);
        try t.expectEqualStrings(&body, pack.values[0]);
    }
}

// LZ4 token: literal count in high nibble, match count minus four in low.
// A saturated nibble is extended by a run of 255 bytes and one remainder.
fn putLength(dst: []u8, pos: *usize, len: usize) bool {
    if (len < 15) return true;
    const extra = len - 15;
    const n = extra / 255;
    if (dst.len - pos.* <= n) return false;
    @memset(dst[pos.*..][0..n], 255);
    dst[pos.* + n] = @intCast(extra % 255);
    pos.* += n + 1;
    return true;
}

fn emitLiterals(dst: []u8, pos: *usize, literals: B, match: usize) bool {
    if (pos.* == dst.len) return false;
    dst[pos.*] = @intCast(@as(u8, @min(literals.len, 15)) * 16 + @min(match, 15));
    pos.* += 1;
    if (!putLength(dst, pos, literals.len) or literals.len > dst.len - pos.*) return false;
    @memcpy(dst[pos.*..][0..literals.len], literals);
    pos.* += literals.len;
    return true;
}

fn bucketAt(src: B, i: usize) usize {
    return (mem.readInt(u64, src[i..][0..8], .little) *% 889523592379 << 24) >> 50;
}

/// Independent block, no dictionary. Provide n + n/255 + 16 bytes for worst case.
pub fn compress(src: B, dst: []u8) ?usize {
    var table: [16384]u16 = @splat(0);
    var anchor: usize = 0;
    var i: usize = 1;
    var pos: usize = 0;
    while (i <= src.len -| 12) {
        const word = mem.readInt(u32, src[i..][0..4], .little);
        const bucket = bucketAt(src, i);
        const distance = @as(u16, @truncate(i)) -% table[bucket];
        table[bucket] = @truncate(i);
        if (distance == 0 or mem.readInt(u32, src[i - distance ..][0..4], .little) != word) {
            i += 1 + ((i - anchor) >> 6);
            continue;
        }
        var start = i;
        while (start > anchor and start > distance and src[start - 1] == src[start - distance - 1]) start -= 1;
        i += 4;
        const end = src.len - 5;
        while (end - i >= 8) : (i += 8) {
            const diff = mem.readInt(u64, src[i..][0..8], .little) ^ mem.readInt(
                u64,
                src[i - distance ..][0..8],
                .little,
            );
            if (diff != 0) {
                i += @ctz(diff) / 8;
                break;
            }
        }
        while (i < end and src[i] == src[i - distance]) i += 1;
        const match = i - start - 4;
        if (!emitLiterals(dst, &pos, src[anchor..start], match) or dst.len - pos < 2) return null;
        mem.writeInt(u16, dst[pos..][0..2], @intCast(distance), .little);
        pos += 2;
        if (!putLength(dst, &pos, match)) return null;
        anchor = i;
    }
    if (!emitLiterals(dst, &pos, src[anchor..], 0)) return null;
    return pos;
}

fn getLength(src: B, pos: *usize, nibble: u8) !usize {
    var len: usize = nibble;
    if (len == 15) {
        while (true) {
            if (pos.* == src.len) return error.Corrupt;
            const b = src[pos.*];
            pos.* += 1;
            len = std.math.add(usize, len, b) catch return error.Corrupt;
            if (b != 255) break;
        }
    }
    return len;
}

pub fn decompress(src: B, dst: []u8) !void {
    var pos: usize = 0;
    var out: usize = 0;
    while (pos < src.len) {
        const token = src[pos];
        pos += 1;
        const n = try getLength(src, &pos, token >> 4);
        if (n > src.len - pos or n > dst.len - out) return error.Corrupt;
        @memcpy(dst[out..][0..n], src[pos..][0..n]);
        pos += n;
        out += n;
        if (pos == src.len and out == dst.len and token & 15 == 0) return;
        if (src.len - pos < 2) return error.Corrupt;
        const offset = mem.readInt(u16, src[pos..][0..2], .little);
        pos += 2;
        if (offset == 0 or offset > out) return error.Corrupt;
        const extra = try getLength(src, &pos, token & 15);
        if (dst.len - out < 4 or extra > dst.len - out - 4) return error.Corrupt;
        // Double the initialized pattern each pass, keeping memcpy disjoint.
        const base = out - offset;
        const end = out + 4 + extra;
        while (out < end) {
            const chunk = @min(out - base, end - out);
            @memcpy(dst[out..][0..chunk], dst[base..][0..chunk]);
            out += chunk;
        }
    }
    return error.Corrupt;
}

test "store extent I/O failures keep the previous sealed contents" {
    try @import("publication.zig").fail_io.check(replaceExtent);
}

fn replaceExtent(io: Io, failure: ?@import("fail_io.zig").Failure) !void {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try write(t.allocator, t.io, tmp.dir, "pack", &.{.{ .bytes = "before" }});
    const result = write(t.allocator, io, tmp.dir, "pack", &.{.{ .bytes = "after" }});
    if (failure) |f| try t.expectError(f.err, result) else try result;
    var pack = try open(t.allocator, t.io, tmp.dir, "pack");
    defer pack.deinit();
    const expected: B = if (failure == null) "after" else "before";
    try t.expectEqualStrings(expected, pack.lookup(hash(expected)) orelse return error.MissingValue);
}
