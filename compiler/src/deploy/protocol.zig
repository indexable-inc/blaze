//! Stop and wait. A fresh session re-probes after loss. Staged data
//! survives the session. Ordered references use an independent sequence.
const std = @import("std");
const wire = @import("wire.zig");
const cas = @import("../cas.zig");
const Bytes = []const u8;
const mem = std.mem;
const Id = [32]u8;
const batch = wire.chunk / 32;
const stage = 4;
const refs = 8;

fn request(peer: anytype, key: Id, frame: wire.Frame, expected: ?Id) !Bytes {
    var buf: [wire.mtu]u8 = undefined;
    const response = try wire.decode(try peer.exchange(try wire.encode(&buf, key, frame)), key);
    if (response.conn != frame.conn or response.seq != frame.seq or response.flags != 0) return error.InvalidAdmission;
    if (response.op == .cancel) return error.AdmissionRejected;
    if (expected) |id| {
        if (response.op != .settle or !mem.eql(u8, response.payload, &id)) return error.InvalidAdmission;
    } else if (response.op != .pull or (frame.op != .probe and response.payload.len != 0)) {
        return error.InvalidAdmission;
    }
    return response.payload;
}

fn part(bytes: Bytes, header: usize, index: usize) Bytes {
    if (index == 0) return bytes[0..header];
    const start = header + (index - 1) * wire.chunk;
    return bytes[start..@min(bytes.len, start + wire.chunk)];
}

pub fn transfer(
    a: mem.Allocator,
    peer: anytype,
    key: Id,
    conn: u64,
    bytes: Bytes,
    header_len: usize,
    id: Id,
    full: bool,
) !void {
    if (bytes.len == 0 or header_len > bytes.len or header_len > wire.chunk or header_len == 0) {
        return error.InvalidLength;
    }
    if (full) {
        var it = mem.window(u8, bytes, wire.chunk, wire.chunk);
        var seq: u64 = 0;
        while (it.next()) |data| : (seq += 1) {
            const final = (seq + 1) * wire.chunk >= bytes.len;
            _ = try request(
                peer,
                key,
                .{ .conn = conn, .seq = seq, .op = .data, .flags = @intFromBool(final), .payload = data },
                if (final) id else null,
            );
        }
        return;
    }
    const count = 1 + (bytes.len - header_len + wire.chunk - 1) / wire.chunk;
    const hashes = try a.alloc(Id, count);
    defer a.free(hashes);
    var seq: u64 = 0;
    var offset: usize = 0;
    while (offset < count) : (offset += batch) {
        const group = hashes[offset..@min(count, offset + batch)];
        for (group, offset..) |*h, i| h.* = cas.hashRaw(part(bytes, header_len, i));
        const hits = try request(
            peer,
            key,
            .{ .conn = conn, .seq = seq, .op = .probe, .flags = stage, .payload = mem.sliceAsBytes(group) },
            null,
        );
        seq += 1;
        if (hits.len != group.len) return error.InvalidAdmission;
        var present: [batch]u8 = undefined;
        @memcpy(present[0..hits.len], hits);
        for (present[0..group.len], 0..) |hit, i| {
            if (hit > 1) return error.InvalidAdmission;
            if (hit == 1 or duplicate(group[0..i], group[i])) continue;
            _ = try request(
                peer,
                key,
                .{
                    .conn = conn,
                    .seq = seq,
                    .op = .data,
                    .flags = stage,
                    .payload = part(bytes, header_len, offset + i),
                },
                null,
            );
            seq += 1;
        }
    }
    offset = 0;
    while (offset < count) : (offset += batch) {
        const end = @min(count, offset + batch);
        _ = try request(
            peer,
            key,
            .{
                .conn = ~conn,
                .seq = offset / batch,
                .op = .data,
                .flags = refs | @as(u16, @intFromBool(end == count)),
                .payload = mem.sliceAsBytes(hashes[offset..end]),
            },
            if (end == count) id else null,
        );
    }
}

fn duplicate(prior: []const Id, id: Id) bool {
    for (prior) |h| if (cas.idEql(id, h)) return true;
    return false;
}

test {
    _ = @import("scripted.zig");
}
