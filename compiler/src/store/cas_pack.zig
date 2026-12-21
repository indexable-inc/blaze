//! Version-one .zbp wire layout. The slab owns allocation and indexing.
const std = @import("std");
const cas = @import("../cas.zig");
const PackSlab = cas.PackSlab;
const PackError = cas.PackError;
const EntryKind = cas.EntryKind;
const ContentId = cas.ContentId;
const header_size = PackSlab.header_size;
const entry_record_size = PackSlab.entry_record_size;
const format_version = PackSlab.format_version;
const magic = PackSlab.magic;

pub fn encodedSize(entry_count: u32, payload_len: u32) error{Overflow}!usize {
    const table_bytes = std.math.mul(usize, entry_count, entry_record_size) catch return error.Overflow;
    const body_bytes = std.math.add(usize, table_bytes, payload_len) catch return error.Overflow;
    return std.math.add(usize, header_size, body_bytes) catch return error.Overflow;
}

pub fn encode(self: *const PackSlab, out: []u8) void {
    const entry_count: u32 = @intCast(self.entries.len);
    const payload_len: u32 = @intCast(self.payload.items.len);
    @memcpy(out[0..4], &magic);
    std.mem.writeInt(u32, out[4..8], format_version, .little);
    std.mem.writeInt(u32, out[8..12], entry_count, .little);
    std.mem.writeInt(u32, out[12..16], payload_len, .little);

    const ids = self.entries.items(.id);
    const offs = self.entries.items(.offset);
    const lens = self.entries.items(.len);
    const kinds = self.entries.items(.kind);

    var cursor: usize = header_size;
    for (0..self.entries.len) |i| {
        @memcpy(out[cursor .. cursor + 32], &ids[i]);
        std.mem.writeInt(u32, out[cursor + 32 ..][0..4], offs[i], .little);
        std.mem.writeInt(u32, out[cursor + 36 ..][0..4], lens[i], .little);
        out[cursor + 40] = @backingInt(kinds[i]);
        out[cursor + 41] = 0;
        out[cursor + 42] = 0;
        out[cursor + 43] = 0;
        cursor += entry_record_size;
    }

    @memcpy(out[cursor .. cursor + payload_len], self.payload.items);

    @memcpy(out[16..48], &seal(out));
}

fn seal(bytes: []const u8) ContentId {
    var hasher = std.crypto.hash.Blake3.init(.{});
    hasher.update("blaze.pack.slab.v1:");
    hasher.update(bytes[0..16]);
    hasher.update(bytes[header_size..]);
    var digest: ContentId = undefined;
    hasher.final(&digest);
    return digest;
}

pub const Header = struct { entry_count: u32, payload: []const u8 };
pub fn verify(bytes: []const u8) PackError!Header {
    if (bytes.len < header_size) return error.TruncatedPack;
    if (!std.mem.eql(u8, bytes[0..4], &magic)) return error.InvalidMagic;
    const ver = std.mem.readInt(u32, bytes[4..8], .little);
    if (ver != format_version) return error.UnsupportedVersion;

    const entry_count = std.mem.readInt(u32, bytes[8..12], .little);
    const payload_len = std.mem.readInt(u32, bytes[12..16], .little);
    const expected_total = encodedSize(entry_count, payload_len) catch return error.TruncatedPack;
    if (bytes.len != expected_total) return error.TruncatedPack;

    // Verify whole-slab BLAKE3 seal first (rejects any 1-bit tamper in header/table/payload).
    const expected_digest = seal(bytes);
    if (!std.mem.eql(u8, bytes[16..48], &expected_digest)) {
        return error.CorruptHeaderDigest;
    }

    return .{ .entry_count = entry_count, .payload = bytes[expected_total - payload_len ..] };
}

pub fn readEntry(bytes: *const [entry_record_size]u8) PackError!cas.PackEntry {
    const id: ContentId = bytes[0..32].*;
    const off = std.mem.readInt(u32, bytes[32..][0..4], .little);
    const len = std.mem.readInt(u32, bytes[36..][0..4], .little);
    const kind_raw = bytes[40];
    if (bytes[41] != 0 or bytes[42] != 0 or bytes[43] != 0) {
        return error.CorruptEntryBounds;
    }
    const kind = std.enums.fromInt(EntryKind, kind_raw) orelse return error.InvalidEntryKind;

    return .{ .id = id, .offset = off, .len = len, .kind = kind };
}
