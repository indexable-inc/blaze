//! Deterministic peer for the deploy protocol. Keep the chunk store across sessions.
const std = @import("std");
const t = std.testing;
const wire = @import("wire.zig");
const protocol = @import("protocol.zig");
const hash = @import("../cas.zig").hashRaw;
const Bytes = []const u8;
const mem = std.mem;
const key: [32]u8 = @splat(11);
const header_len = 127;
const image = @as([header_len]u8, @splat(1)) ++ @as([wire.chunk]u8, @splat(2)) ++ @as([47]u8, @splat(3));
const Fault = enum { none, truncate, reorder, wrong_mac, replay, capture, drop_ack };

const Peer = struct {
    fault: Fault,
    count: usize = 3,
    tx: usize = 0,
    rx: usize = 0,
    response: [wire.mtu]u8 = undefined,
    saved: usize = 0,
    hashes: [3][32]u8 = undefined,
    cached: [3]?[32]u8 = @splat(null),
    id: [32]u8 = undefined,
    sent: usize = 0,
    rounds: usize = 0,
    admissions: usize = 0,

    fn attempt(self: *Peer, conn: u64, bytes: Bytes) !void {
        self.sent = 0;
        self.rounds = 0;
        self.hashes = .{
            hash(bytes[0..header_len]),              hash(bytes[header_len..][0..wire.chunk]),
            hash(bytes[header_len + wire.chunk ..]),
        };
        self.id = hash(bytes);
        try protocol.transfer(t.allocator, self, key, conn, bytes, header_len, self.id, false);
    }

    pub fn exchange(self: *Peer, request: Bytes) !Bytes {
        const f = try wire.decode(request, key);
        self.rounds += 1;
        self.tx += request.len;
        var reply: wire.Frame = .{ .conn = f.conn, .seq = f.seq, .op = .pull, .flags = 0, .payload = "" };
        var hits: [3]u8 = undefined;
        const present = hits[0..self.count];
        for (self.hashes[0..self.count], self.cached[0..self.count], 0..) |digest, cached, i| {
            present[i] = @intFromBool(if (cached) |old| mem.eql(u8, &digest, &old) else false);
        }
        const manifest = mem.sliceAsBytes(self.hashes[0..self.count]);
        switch (f.op) {
            .probe => {
                try t.expectEqual(4, f.flags);
                try t.expectEqualSlices(u8, manifest, f.payload);
                reply.payload = present;
            },
            .data => switch (f.flags) {
                4 => {
                    const missing = mem.findScalar(u8, present, 0) orelse return error.RedundantUpload;
                    try t.expectEqual(self.hashes[missing], hash(f.payload));
                    self.cached[missing] = self.hashes[missing];
                    self.sent += f.payload.len;
                    if (self.fault == .drop_ack and missing == 1) return error.Timeout;
                },
                9 => {
                    try t.expectEqualSlices(u8, manifest, f.payload);
                    try t.expect(mem.allEqual(u8, present, 1));
                    self.admissions += 1;
                    reply.op = .settle;
                    reply.payload = &self.id;
                },
                else => return error.UnexpectedFlags,
            },
            .pull, .settle, .cancel => return error.UnexpectedRequest,
        }
        switch (self.fault) {
            .reorder => reply.seq += 1,
            .replay => return self.response[0..self.saved],
            .none, .capture, .truncate, .wrong_mac, .drop_ack => {},
        }
        const packet = try wire.encode(&self.response, key, reply);
        self.saved = packet.len;
        self.rx += packet.len;
        if (self.fault == .capture) return error.Timeout;
        if (self.fault == .truncate) return packet[0 .. packet.len - 1];
        if (self.fault == .wrong_mac) self.response[36] ^= 1;
        return packet;
    }
};

test "deploy scripted peer rejects truncation, wrong MAC, reordered and replayed replies" {
    for ([_]Fault{ .truncate, .wrong_mac, .reorder, .replay }, [_]anyerror{
        error.InvalidLength,
        error.InvalidMac,
        error.InvalidAdmission,
        error.InvalidAdmission,
    }) |fault, expected| {
        var peer: Peer = .{ .fault = fault };
        if (fault == .replay) {
            // Save a real empty-cache response from an earlier connection.
            peer.fault = .capture;
            try t.expectError(error.Timeout, peer.attempt(10, &image));
            peer.fault = .replay;
        }
        try t.expectError(expected, peer.attempt(11, &image));
        try t.expectEqual(0, peer.sent);
        try t.expectEqual(0, peer.admissions);
    }
}

test "deploy scripted peer resumes after a dropped ACK and deduplicates unchanged code" {
    var peer: Peer = .{ .fault = .drop_ack };
    try t.expectError(error.Timeout, peer.attempt(20, &image));
    try t.expectEqual(header_len + wire.chunk, peer.sent);
    try t.expectEqual(0, peer.admissions);
    peer.fault = .none;
    try peer.attempt(21, &image);
    try t.expectEqual(47, peer.sent);
    try t.expectEqual(3, peer.rounds);
    try peer.attempt(22, &image);
    try t.expectEqual(0, peer.sent);
    try t.expectEqual(2, peer.rounds);
    var changed = image;
    changed[0] ^= 1;
    changed[changed.len - 1] ^= 1;
    try peer.attempt(23, &changed);
    try t.expectEqual(header_len + 47, peer.sent);
    try t.expectEqual(4, peer.rounds);
    try t.expectEqual(3, peer.admissions);
}

test "deploy one changed prebuilt function measures both authenticated directions" {
    const args = @import("args.zig");
    const artifact = @import("artifact.zig");
    const bundle = @import("../store/bundle.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var init: std.process.Init = undefined;
    init.arena = &arena;
    init.io = t.io;
    init.gpa = t.allocator;
    init.minimal.environ = .empty;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(t.io, ".", a), "app.bin" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "seed", .data = &key });
    const seed = try tmp.dir.realPathFileAlloc(t.io, "seed", a);
    var peer: Peer = .{ .fault = .none, .count = 2 };
    for ([_]Bytes{ "\xb8\x29\x00\x00\x00\xc3", "\xb8\x2a\x00\x00\x00\xc3" }, 1..) |source, conn| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app.bin", .data = source });
        const cfg = try args.parse(&.{ "--code", path, "--isa", "sfi_x86_64", "--dry-run", "--key", seed });
        const bytes = try artifact.build(init, cfg);
        const pkg = try bundle.DeployPackage.decode(bytes);
        const n = bytes.len - pkg.code.len;
        peer.hashes[0] = hash(bytes[0..n]);
        peer.hashes[1] = hash(pkg.code);
        peer.id = pkg.manifest.bundle_id;
        peer.tx = 0;
        peer.rx = 0;
        peer.rounds = 0;
        try protocol.transfer(t.allocator, &peer, key, conn, bytes, n, peer.id, false);
        try t.expectEqual(4, peer.rounds);
        try t.expectEqual(bytes.len + 592, peer.tx);
        try t.expectEqual(498, peer.rx);
    }
}
