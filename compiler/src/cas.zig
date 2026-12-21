//! SIMD BLAKE3 Content-Addressed Store, Flat String Interner, and `.zbp` Pack Slab.
//!
//! Silicon-floor invariants:
//! - Zero external dependencies; uses Zig 0.17.1 SIMD `std.crypto.hash.Blake3`.
//! - Domain-separated `ContentId` and `ItemKey` with length-prefixed domain framing.
//! - `StringInterner`: single contiguous byte arena + `std.MultiArrayList(SymSpan)` +
//!   flat power-of-2 open-addressed hash table (zero per-string heap allocations).
//! - `PackSlab`: flat `std.MultiArrayList(PackEntry)` + single payload slab,
//!   verify-once BLAKE3 `.zbp` serialization with 1-bit tamper rejection across
//!   header, entry table, and payload.

const wire = @import("store/cas_pack.zig");
const std = @import("std");
const cpu_features = @import("cpu_features.zig");
const builtin = @import("builtin");
const Allocator = std.mem.Allocator;
const Blake3 = std.crypto.hash.Blake3;

/// Ephemeral table hashing and simulation only, outside ContentId.
pub const m5_alien = @import("accel/m5_alien.zig");
pub const pacgaHash64 = m5_alien.pacgaHash64;
pub const aeseMix128 = m5_alien.aeseMix128;

pub const ContentId = [32]u8;
pub const ItemKey = [32]u8;

pub const zero_id: ContentId = @splat(0);

/// Raw BLAKE3-256 digest (matches official BLAKE3 test vectors).
pub fn hashRaw(data: []const u8) ContentId {
    var out: ContentId = undefined;
    Blake3.hash(data, &out, .{});
    return out;
}

/// Domain-separated BLAKE3-256 digest.
/// Frames `domain` with a little-endian `u32` byte length so distinct domains
/// can never collide via prefix concatenation.
pub fn hashDomain(domain: []const u8, payload: []const u8) ContentId {
    var hasher = Blake3.init(.{});
    var len_buf: [4]u8 = undefined;
    std.mem.writeInt(u32, &len_buf, @intCast(domain.len), .little);
    hasher.update(&len_buf);
    hasher.update(domain);
    hasher.update(payload);
    var out: ContentId = undefined;
    hasher.final(&out);
    return out;
}

/// Domain-separated item-level cache key covering crate identity, item path,
/// canonical body content hash, and cfg environment hash.
pub fn computeItemKey(
    crate_id: ContentId,
    item_path: []const u8,
    body_hash: ContentId,
    cfg_hash: ContentId,
) ItemKey {
    var hasher = Blake3.init(.{});
    const domain = "blaze.item.key.v1";
    var len_buf: [4]u8 = undefined;
    std.mem.writeInt(u32, &len_buf, @intCast(domain.len), .little);
    hasher.update(&len_buf);
    hasher.update(domain);
    hasher.update(&crate_id);
    std.mem.writeInt(u32, &len_buf, @intCast(item_path.len), .little);
    hasher.update(&len_buf);
    hasher.update(item_path);
    hasher.update(&body_hash);
    hasher.update(&cfg_hash);
    var out: ItemKey = undefined;
    hasher.final(&out);
    return out;
}

pub fn idEql(a: ContentId, b: ContentId) bool {
    return std.mem.eql(u8, &a, &b);
}

pub fn formatHex(id: ContentId) [64]u8 {
    return std.fmt.bytesToHex(id, .lower);
}

/// Dense 32-bit interned symbol identifier.
pub const SymId = enum(u32) {
    empty = 0,
    _,

    pub inline fn index(self: SymId) u32 {
        return @backingInt(self);
    }
};

pub const SymSpan = struct {
    off: u32,
    len: u32,
    hash: u64,
};

/// Single-arena, zero-per-string-alloc interner backed by `std.MultiArrayList(SymSpan)`
/// and a flat open-addressed power-of-2 index table.
pub const StringInterner = struct {
    parent: ?*const StringInterner = null,
    first_local: u32 = 0,
    bytes: std.ArrayListUnmanaged(u8) = .empty,
    spans: std.MultiArrayList(SymSpan) = .{},
    /// Open-addressed hash table storing `sym_index + 1` (0 = empty slot).
    slots: []u32 = &.{},

    const empty_slot: u32 = 0;

    /// Borrow the frozen workspace for one wave. Only misses allocate in the
    /// worker arena. IDs at or above first_local are private to this overlay.
    pub fn overlay(self: *const StringInterner) StringInterner {
        return .{ .parent = self, .first_local = @intCast(@max(1, self.count())) };
    }

    pub fn init(gpa: Allocator) Allocator.Error!StringInterner {
        var self = StringInterner{};
        errdefer self.deinit(gpa);
        // Reserve SymId.empty = 0 for "".
        try self.spans.append(gpa, .{ .off = 0, .len = 0, .hash = hashBytes("") });
        try self.rehash(gpa, 64);
        return self;
    }

    pub fn initCapacity(gpa: Allocator, expected_strings: usize, expected_bytes: usize) Allocator.Error!StringInterner {
        var self = StringInterner{};
        errdefer self.deinit(gpa);
        try self.bytes.ensureTotalCapacity(gpa, expected_bytes);
        try self.spans.ensureTotalCapacity(gpa, expected_strings + 1);
        try self.spans.append(gpa, .{ .off = 0, .len = 0, .hash = hashBytes("") });
        const table_cap = nextPow2(@max(64, expected_strings * 2));
        try self.rehash(gpa, table_cap);
        return self;
    }

    pub fn deinit(self: *StringInterner, gpa: Allocator) void {
        self.bytes.deinit(gpa);
        self.spans.deinit(gpa);
        if (self.slots.len > 0) gpa.free(self.slots);
        self.* = .{};
    }

    pub fn count(self: *const StringInterner) usize {
        return self.first_local + self.spans.len;
    }

    pub fn get(self: *const StringInterner, id: SymId) []const u8 {
        if (id == .empty) return "";
        if (id.index() < self.first_local) return self.parent.?.get(id);
        const idx = id.index() - self.first_local;
        const offs = self.spans.items(.off);
        const lens = self.spans.items(.len);
        const off: usize = offs[idx];
        const len: usize = lens[idx];
        return self.bytes.items[off .. off + len];
    }

    pub fn lookup(self: *const StringInterner, text: []const u8) ?SymId {
        if (text.len == 0) return .empty;
        return self.lookupHashed(text, hashBytes(text));
    }

    fn lookupHashed(self: *const StringInterner, text: []const u8, h: u64) ?SymId {
        if (self.parent) |parent| if (parent.lookupHashed(text, h)) |existing| return existing;
        if (self.slots.len == 0) return null;
        const mask = self.slots.len - 1;
        var pos: usize = @truncate(h & mask);
        const offs = self.spans.items(.off);
        const lens = self.spans.items(.len);
        const hashes = self.spans.items(.hash);
        while (true) {
            const slot = self.slots[pos];
            if (slot == empty_slot) return null;
            const sym_idx = slot - 1;
            if (hashes[sym_idx] == h and lens[sym_idx] == text.len) {
                const off = offs[sym_idx];
                if (std.mem.eql(u8, self.bytes.items[off .. off + lens[sym_idx]], text)) {
                    return @fromBackingInt(@intCast(self.first_local + sym_idx));
                }
            }
            pos = (pos + 1) & mask;
        }
    }

    pub fn intern(self: *StringInterner, gpa: Allocator, text: []const u8) Allocator.Error!SymId {
        if (text.len == 0) return .empty;
        const h = hashBytes(text);
        if (self.parent) |parent| if (parent.lookupHashed(text, h)) |existing| return existing;
        if (self.slots.len == 0) {
            if (self.count() == 0) {
                try self.spans.append(gpa, .{ .off = 0, .len = 0, .hash = hashBytes("") });
            }
            try self.rehash(gpa, 64);
        }
        // Maintain <= 70% load factor.
        if ((self.spans.len + 1) * 10 >= self.slots.len * 7) {
            try self.rehash(gpa, self.slots.len * 2);
        }

        const mask = self.slots.len - 1;
        var pos: usize = @truncate(h & mask);
        const offs = self.spans.items(.off);
        const lens = self.spans.items(.len);
        const hashes = self.spans.items(.hash);
        while (true) {
            const slot = self.slots[pos];
            if (slot == empty_slot) break;
            const sym_idx = slot - 1;
            if (hashes[sym_idx] == h and lens[sym_idx] == text.len) {
                const off = offs[sym_idx];
                if (std.mem.eql(u8, self.bytes.items[off .. off + lens[sym_idx]], text)) {
                    return @fromBackingInt(@intCast(self.first_local + sym_idx));
                }
            }
            pos = (pos + 1) & mask;
        }

        if (self.count() >= std.math.maxInt(u32)) return error.OutOfMemory;
        const off = try appendRecord(&self.bytes, gpa, text);
        errdefer self.bytes.items.len = off;
        const len: u32 = @intCast(text.len);
        const sym_idx: u32 = @intCast(self.spans.len);
        try self.spans.append(gpa, .{ .off = off, .len = len, .hash = h });
        self.slots[pos] = sym_idx + 1;
        return @fromBackingInt(@intCast(self.first_local + sym_idx));
    }

    fn rehash(self: *StringInterner, gpa: Allocator, new_cap: usize) Allocator.Error!void {
        const cap = nextPow2(@max(64, new_cap));
        const new_slots = try gpa.alloc(u32, cap);
        @memset(new_slots, empty_slot);
        const mask = cap - 1;
        const hashes = self.spans.items(.hash);
        // Only the root stores the empty string.
        const start: usize = if (self.parent == null) 1 else 0;
        for (start..self.spans.len) |i| {
            var pos: usize = @truncate(hashes[i] & mask);
            while (new_slots[pos] != empty_slot) {
                pos = (pos + 1) & mask;
            }
            new_slots[pos] = @intCast(i + 1);
        }
        if (self.slots.len > 0) gpa.free(self.slots);
        self.slots = new_slots;
    }

    inline fn hashBytes(bytes: []const u8) u64 {
        if (comptime builtin.cpu.arch == .aarch64) {
            if (cpu_features.native().crc32) return crcArm(bytes);
        }
        return @call(.never_inline, std.hash.crc.@"CRC-32/ISCSI".hash, .{bytes});
    }

    // Slot selection only. Equality always compares the original bytes.
    inline fn crcArm(bytes: []const u8) u32 {
        var crc: u32 = 0xffffffff;
        var rest = bytes;
        while (rest.len >= 8) : (rest = rest[8..]) {
            crc = asm (".arch_extension crc\ncrc32cx w9, w9, %[word]"
                : [result] "={x9}" (-> u32),
                : [seed] "{x9}" (crc),
                  [word] "r" (std.mem.readInt(u64, rest[0..8], .little)),
            );
        }
        for (rest) |byte| {
            crc = asm (".arch_extension crc\ncrc32cb w9, w9, w10"
                : [result] "={x9}" (-> u32),
                : [seed] "{x9}" (crc),
                  [byte] "{x10}" (@as(u32, byte)),
            );
        }
        return ~crc;
    }

    fn nextPow2(n: usize) usize {
        if (n <= 1) return 1;
        return std.math.ceilPowerOfTwo(usize, n) catch std.math.maxInt(usize);
    }
};

test "fast.interner crc32cx and crc32cb match portable CRC32C for unaligned words and tails" {
    _ = cpu_features;
    try std.testing.expectEqual(@as(u64, 0xe3069283), StringInterner.hashBytes("123456789"));
    const bytes = "_unaligned_string_with_tail";
    for (1..bytes.len + 1) |end| {
        const key = bytes[1..end];
        try std.testing.expectEqual(@as(u64, std.hash.crc.@"CRC-32/ISCSI".hash(key)), StringInterner.hashBytes(key));
    }
}

test "worker symbol overlays share existing IDs and isolate misses across rehash" {
    const gpa = std.testing.allocator;
    var root = try StringInterner.init(gpa);
    defer root.deinit(gpa);
    const shared = try root.intern(gpa, "shared");
    var local = root.overlay();
    defer local.deinit(gpa);
    try std.testing.expectEqual(shared, try local.intern(gpa, "shared"));
    try std.testing.expectEqual(@as(usize, 0), local.slots.len);
    try std.testing.expectEqualStrings("shared", local.get(shared));
    const first = try local.intern(gpa, "private");
    try std.testing.expectEqual(root.count(), @as(usize, first.index()));
    for (0..80) |i| {
        var buf: [8]u8 = undefined;
        _ = try local.intern(gpa, try std.fmt.bufPrint(&buf, "{d}", .{i}));
    }
    try std.testing.expectEqual(first, local.lookup("private").?);
    try std.testing.expectEqualStrings("private", local.get(first));
    try std.testing.expectEqual(root.count() + 81, local.count());
    try std.testing.expect(root.lookup("private") == null);
}

pub const EntryKind = enum(u8) {
    source = 0,
    tokens = 1,
    ast = 2,
    macro_def = 3,
    manifest = 4,
    blob = 5,
};

pub const PackEntry = struct {
    id: ContentId,
    offset: u32,
    len: u32,
    kind: EntryKind,
};

pub const PackError = error{
    InvalidMagic,
    UnsupportedVersion,
    TruncatedPack,
    CorruptHeaderDigest,
    CorruptEntryBounds,
    CorruptEntryDigest,
    InvalidEntryKind,
    OutOfMemory,
};

/// Flat `.zbp` content-addressed pack slab backed by `std.MultiArrayList(PackEntry)`
/// and a single contiguous payload buffer with verify-once BLAKE3 integrity.
pub const PackSlab = struct {
    entries: std.MultiArrayList(PackEntry) = .{},
    payload: std.ArrayListUnmanaged(u8) = .empty,
    /// Open-addressed index mapping ContentId -> entry_index + 1 (0 = empty).
    index_slots: []u32 = &.{},

    pub const magic = [4]u8{ 'Z', 'B', 'P', '1' };
    pub const format_version: u32 = 1;
    /// Fixed binary header size:
    ///   [0..4]   magic ("ZBP1")
    ///   [4..8]   version (u32 LE)
    ///   [8..12]  entry_count (u32 LE)
    ///   [12..16] payload_len (u32 LE)
    ///   [16..48] slab_digest (BLAKE3 over [0..16] || entry_table || payload)
    pub const header_size: usize = 48;
    /// Fixed serialized entry record size:
    ///   [0..32]  ContentId
    ///   [32..36] offset (u32 LE)
    ///   [36..40] len (u32 LE)
    ///   [40]     kind (u8)
    ///   [41..44] reserved (3 zero bytes)
    pub const entry_record_size: usize = 44;

    const empty_slot: u32 = 0;

    pub fn deinit(self: *PackSlab, gpa: Allocator) void {
        self.entries.deinit(gpa);
        self.payload.deinit(gpa);
        if (self.index_slots.len > 0) gpa.free(self.index_slots);
        self.* = .{};
    }

    pub fn count(self: *const PackSlab) usize {
        return self.entries.len;
    }

    /// Compute domain-separated content ID for a `(kind, data)` record.
    pub fn contentIdFor(kind: EntryKind, data: []const u8) ContentId {
        var hasher = Blake3.init(.{});
        hasher.update("blaze.pack.entry.v1:");
        const k: [1]u8 = .{@backingInt(kind)};
        hasher.update(&k);
        hasher.update(data);
        var out: ContentId = undefined;
        hasher.final(&out);
        return out;
    }

    /// Insert a blob into the slab (deduplicated by `ContentId`).
    pub fn put(self: *PackSlab, gpa: Allocator, kind: EntryKind, data: []const u8) Allocator.Error!ContentId {
        const id = contentIdFor(kind, data);
        if (self.findIndex(id) != null) return id;

        if (self.index_slots.len == 0) {
            try self.rehash(gpa, 64);
        } else if ((self.entries.len + 1) * 10 >= self.index_slots.len * 7) {
            try self.rehash(gpa, self.index_slots.len * 2);
        }

        if (self.entries.len >= std.math.maxInt(u32)) return error.OutOfMemory;
        const off = try appendRecord(&self.payload, gpa, data);
        errdefer self.payload.items.len = off;
        const len: u32 = @intCast(data.len);
        const idx: u32 = @intCast(self.entries.len);
        try self.entries.append(gpa, .{
            .id = id,
            .offset = off,
            .len = len,
            .kind = kind,
        });
        self.insertSlot(id, idx);
        return id;
    }

    pub fn get(self: *const PackSlab, id: ContentId) ?[]const u8 {
        const idx = self.findIndex(id) orelse return null;
        const offs = self.entries.items(.offset);
        const lens = self.entries.items(.len);
        const off: usize = offs[idx];
        const len: usize = lens[idx];
        return self.payload.items[off .. off + len];
    }

    pub fn getKind(self: *const PackSlab, id: ContentId) ?EntryKind {
        const idx = self.findIndex(id) orelse return null;
        return self.entries.items(.kind)[idx];
    }

    /// Serialize to a single contiguous `.zbp` byte buffer sealed with a BLAKE3 digest.
    pub fn serialize(self: *const PackSlab, gpa: Allocator) Allocator.Error![]u8 {
        const entry_count: u32 = @intCast(self.entries.len);
        const payload_len: u32 = @intCast(self.payload.items.len);
        const total = wire.encodedSize(entry_count, payload_len) catch return error.OutOfMemory;
        const out = try gpa.alloc(u8, total);
        wire.encode(self, out);
        return out;
    }

    /// Verify-once `.zbp` loader: checks magic, version, whole-slab BLAKE3 digest,
    /// entry bounds, and every entry's content digest. Any 1-bit flip anywhere is rejected.
    pub fn deserializeVerified(gpa: Allocator, bytes: []const u8) PackError!PackSlab {
        const header = try wire.verify(bytes);
        const entry_count = header.entry_count;
        const payload_slice = header.payload;
        const payload_len = payload_slice.len;
        var slab = PackSlab{};
        errdefer slab.deinit(gpa);

        try slab.entries.ensureTotalCapacity(gpa, entry_count);
        try slab.payload.ensureTotalCapacity(gpa, payload_len);
        slab.payload.appendSliceAssumeCapacity(payload_slice);

        if (entry_count > 0) {
            try slab.rehash(gpa, @max(64, @as(usize, entry_count) * 2));
        }

        var cursor: usize = header_size;
        var expected_offset: u32 = 0;
        for (0..entry_count) |i| {
            const entry = try wire.readEntry(bytes[cursor..][0..entry_record_size]);
            const id = entry.id;
            const off = entry.offset;
            const len = entry.len;
            const kind = entry.kind;
            // Enforce contiguous non-overlapping payload slices and unique IDs (prevents
            // quadratic probing and repeated-hashing DoS on crafted packs).
            if (off != expected_offset) return error.CorruptEntryBounds;
            const end = std.math.add(u32, off, len) catch return error.CorruptEntryBounds;
            if (end > payload_len) return error.CorruptEntryBounds;
            if (slab.findIndex(id) != null) return error.CorruptEntryBounds;
            expected_offset = end;

            const actual_id = contentIdFor(kind, payload_slice[off..end]);
            if (!idEql(id, actual_id)) return error.CorruptEntryDigest;

            slab.entries.appendAssumeCapacity(entry);
            slab.insertSlot(id, @intCast(i));
            cursor += entry_record_size;
        }
        if (expected_offset != payload_len) return error.CorruptEntryBounds;

        return slab;
    }

    fn findIndex(self: *const PackSlab, id: ContentId) ?usize {
        if (self.index_slots.len == 0) return null;
        const mask = self.index_slots.len - 1;
        var pos: usize = @truncate(slotHash(id) & mask);
        const ids = self.entries.items(.id);
        while (true) {
            const slot = self.index_slots[pos];
            if (slot == empty_slot) return null;
            const idx = slot - 1;
            if (idEql(ids[idx], id)) return idx;
            pos = (pos + 1) & mask;
        }
    }

    fn insertSlot(self: *PackSlab, id: ContentId, idx: u32) void {
        const mask = self.index_slots.len - 1;
        var pos: usize = @truncate(slotHash(id) & mask);
        while (self.index_slots[pos] != empty_slot) {
            pos = (pos + 1) & mask;
        }
        self.index_slots[pos] = idx + 1;
    }

    fn rehash(self: *PackSlab, gpa: Allocator, new_cap: usize) Allocator.Error!void {
        const cap = std.math.ceilPowerOfTwo(usize, @max(64, new_cap)) catch return error.OutOfMemory;
        const new_slots = try gpa.alloc(u32, cap);
        @memset(new_slots, empty_slot);
        if (self.index_slots.len > 0) gpa.free(self.index_slots);
        self.index_slots = new_slots;
        for (self.entries.items(.id), 0..) |id, i| self.insertSlot(id, @intCast(i));
    }

    inline fn slotHash(id: ContentId) u64 {
        return std.mem.readInt(u64, id[0..8], .little);
    }
};

/// A record may borrow this arena. Roll back to the returned offset
/// if adding the corresponding metadata fails.
fn appendRecord(arena: *std.ArrayListUnmanaged(u8), gpa: Allocator, data: []const u8) Allocator.Error!u32 {
    const off = arena.items.len;
    if (off > std.math.maxInt(u32) or data.len > std.math.maxInt(u32) - off) return error.OutOfMemory;
    if (slicesOverlap(arena.items, data) and off + data.len > arena.capacity) {
        const copy = try gpa.dupe(u8, data);
        defer gpa.free(copy);
        try arena.appendSlice(gpa, copy);
    } else {
        try arena.appendSlice(gpa, data);
    }
    return @intCast(off);
}

fn slicesOverlap(backing: []const u8, probe: []const u8) bool {
    if (backing.len == 0 or probe.len == 0) return false;
    const b_start = @intFromPtr(backing.ptr);
    const b_end = b_start + backing.len;
    const p_start = @intFromPtr(probe.ptr);
    const p_end = p_start + probe.len;
    return p_start < b_end and b_start < p_end;
}

/// Order-independent multiset accumulator. Callers track membership and
/// remove only present items. Multiplicities wrap modulo 2^16.
pub const LtHash = struct {
    const Block = @Vector(8, u16);
    blocks: [8]Block align(16) = @splat(@splat(0)),

    comptime {
        std.debug.assert(@sizeOf(LtHash) == 128 and @alignOf(LtHash) == 16);
    }

    // Both the XOF stream and the committed state use little-endian lanes.
    fn swapIfBig(self: *LtHash) void {
        if (builtin.cpu.arch.endian() == .big) {
            for (&self.blocks) |*block| block.* = @byteSwap(block.*);
        }
    }

    pub fn fromItem(item_bytes: []const u8) LtHash {
        var item: LtHash = undefined;
        Blake3.hash(item_bytes, std.mem.asBytes(&item.blocks), .{});
        item.swapIfBig();
        return item;
    }

    pub inline fn add(self: *LtHash, other: LtHash) void {
        inline for (&self.blocks, other.blocks) |*dst, src| dst.* +%= src;
    }

    pub inline fn remove(self: *LtHash, other: LtHash) void {
        inline for (&self.blocks, other.blocks) |*dst, src| dst.* -%= src;
    }

    pub fn update(self: *LtHash, old_item: []const u8, new_item: []const u8) void {
        self.remove(fromItem(old_item));
        self.add(fromItem(new_item));
    }

    pub fn finalize(self: LtHash) ContentId {
        var encoded = self;
        encoded.swapIfBig();
        return hashRaw(std.mem.asBytes(&encoded.blocks));
    }
};

test "LtHash permutation, association and replacement" {
    const a = LtHash.fromItem("a");
    const b = LtHash.fromItem("b");
    const c = LtHash.fromItem("c");
    var abc = a;
    abc.add(b);
    abc.add(c);
    var cab = c;
    cab.add(a);
    cab.add(b);
    try std.testing.expectEqualDeep(abc, cab);
    var bc = b;
    bc.add(c);
    var grouped = a;
    grouped.add(bc);
    try std.testing.expectEqualDeep(abc, grouped);
    abc.update("a", "d");
    bc.add(LtHash.fromItem("d"));
    try std.testing.expectEqual(bc.finalize(), abc.finalize());
    var stream: [128]u8 = undefined;
    Blake3.hash("a", &stream, .{});
    try std.testing.expectEqual(hashRaw(&stream), a.finalize());
}

test "LtHash exact inverse over 1000 items" {
    var sum: LtHash = .{};
    for (0..1000) |i| {
        const item = LtHash.fromItem(std.mem.asBytes(&i));
        const previous = sum;
        sum.add(item);
        var restored = sum;
        restored.remove(item);
        try std.testing.expectEqualDeep(previous, restored);
    }
}

test "LtHash benchmark single replacement in 1000 32-byte items" {
    if (builtin.mode != .fast) return;
    const Timestamp = std.Io.Clock.Timestamp;
    var items: [1000]ContentId = undefined;
    var replacements: [1000]ContentId = undefined;
    var digest: LtHash = .{};
    for (&items, &replacements, 0..) |*item, *replacement, i| {
        item.* = hashRaw(std.mem.asBytes(&i));
        replacement.* = hashRaw(item);
        digest.add(LtHash.fromItem(item));
    }
    const start = Timestamp.now(std.testing.io, .awake);
    for (&items, &replacements) |*item, *replacement| {
        digest.update(item, replacement);
        std.mem.doNotOptimizeAway(digest.finalize());
    }
    const mid = Timestamp.now(std.testing.io, .awake);
    for (&items, replacements) |*item, replacement| {
        item.* = replacement;
        std.mem.doNotOptimizeAway(hashRaw(std.mem.asBytes(&items)));
    }
    const end = Timestamp.now(std.testing.io, .awake);
    std.debug.print("LtHash update + finalize {d} ns/op, BLAKE3 1000 x 32 B {d} ns/op\n", .{
        @divTrunc(start.durationTo(mid).raw.nanoseconds, items.len),
        @divTrunc(mid.durationTo(end).raw.nanoseconds, items.len),
    });
}
