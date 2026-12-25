//! IXTP01 deployment profile. One data shard carries exactly one SC01 frame.
const std = @import("std");
const domainHash = @import("../store/bundle.zig").keyedDomainHash;
const read = std.mem.readInt;
const write = std.mem.writeInt;
const Bytes = []const u8;
const mem = std.mem;
const Key = [32]u8;
const Tag = [16]u8;

pub const mtu: usize = 1200;
const outer = 52;
const inner = 64;
pub const chunk: usize = mtu - outer - inner;
const shard = "IX01\x01\x01\x00\x01\x00\x00";
const magic = "SC01\x01";
const destination = "SC01-DEPLOY-v1\x00\x00";

pub const Op = enum(u8) { probe = 3, settle = 6, pull = 7, data = 8, cancel = 10 };
pub const Frame = struct {
    conn: u64,
    seq: u64,
    op: Op,
    flags: u16,
    payload: Bytes,
};

fn tag(domain: Bytes, key: *const Key, prefix: Bytes, payload: Bytes) Tag {
    return domainHash(domain, &.{ key, prefix, payload })[0..16].*;
}

pub fn encode(buf: *[mtu]u8, key: Key, f: Frame) !Bytes {
    if (mem.allEqual(u8, &key, 0)) return error.InvalidKey;
    if (f.payload.len > chunk) return error.InvalidLength;
    const n: u16 = @intCast(inner + f.payload.len);
    const sc = buf[outer..][0..n];
    @memcpy(sc[0..5], magic);
    sc[5] = @backingInt(f.op);
    write(u16, sc[6..8], f.flags, .little);
    @memcpy(sc[8..24], destination);
    @memset(sc[24..32], 0);
    write(u64, sc[32..40], f.seq, .little);
    write(u32, sc[40..44], @intCast(f.payload.len), .little);
    @memset(sc[44..48], 0);
    sc[48..64].* = tag("SC01-FRAME-v1", &key, sc[0..48], f.payload);
    @memcpy(sc[inner..], f.payload);

    @memcpy(buf[0..10], shard);
    write(u16, buf[10..12], n, .little);
    write(u64, buf[12..20], f.conn, .little);
    write(u64, buf[20..28], f.seq, .little);
    @memset(buf[28..32], 0);
    write(u32, buf[32..36], n, .little);
    buf[36..52].* = tag("IXTP01-DGRAM-v1", &key, buf[0..36], sc);
    return buf[0 .. outer + n];
}

/// The returned payload borrows the datagram. Session ordering belongs to the caller.
pub fn decode(bytes: Bytes, key: Key) !Frame {
    if (mem.allEqual(u8, &key, 0)) return error.InvalidKey;
    if (bytes.len < outer + inner or bytes.len > mtu) return error.InvalidLength;
    const sc = bytes[outer..];
    if (read(u16, bytes[10..12], .little) != sc.len or
        read(u32, bytes[32..36], .little) != sc.len or
        read(u32, sc[40..44], .little) != sc.len - inner) return error.InvalidLength;
    if (!std.crypto.timing_safe.eql(Tag, bytes[36..52].*, tag("IXTP01-DGRAM-v1", &key, bytes[0..36], sc)) or
        !std.crypto.timing_safe.eql(Tag, sc[48..64].*, tag("SC01-FRAME-v1", &key, sc[0..48], sc[inner..])))
    {
        return error.InvalidMac;
    }
    const seq = read(u64, bytes[20..28], .little);
    if (!mem.eql(u8, bytes[0..10], shard) or read(u32, bytes[28..32], .little) != 0 or
        !mem.eql(u8, sc[0..5], magic) or !mem.eql(u8, sc[8..24], destination) or
        read(u64, sc[24..32], .little) != 0 or read(u64, sc[32..40], .little) != seq or
        read(u32, sc[44..48], .little) != 0) return error.InvalidFrame;
    return .{
        .conn = read(u64, bytes[12..20], .little),
        .seq = seq,
        .op = std.enums.fromInt(Op, sc[5]) orelse return error.InvalidOp,
        .flags = read(u16, sc[6..8], .little),
        .payload = sc[inner..],
    };
}

test "deploy authenticates both envelopes and rejects every truncation" {
    const t = std.testing;
    var buf: [mtu]u8 = undefined;
    const key: Key = @splat(5);
    const data: [chunk]u8 = @splat(19);
    const f: Frame = .{ .conn = 0x1122334455667788, .op = .data, .seq = 270, .flags = 1, .payload = &data };
    try t.expectError(error.InvalidKey, encode(&buf, @splat(0), f));
    const packet = try encode(&buf, key, f);
    try t.expectEqual(mtu, packet.len);
    try t.expectEqualDeep(f, try decode(packet, key));
    for (0..packet.len) |n| try t.expectError(error.InvalidLength, decode(packet[0..n], key));
    try t.expectError(error.InvalidMac, decode(packet, @splat(6)));
    buf[mtu - 1] ^= 1;
    try t.expectError(error.InvalidMac, decode(packet, key));
    buf[36..52].* = tag("IXTP01-DGRAM-v1", &key, buf[0..36], buf[outer..]);
    try t.expectError(error.InvalidMac, decode(packet, key));
}
