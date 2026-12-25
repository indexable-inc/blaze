const std = @import("std");
const Io = std.Io;
const Ip = Io.net.IpAddress;
const cwd = Io.Dir.cwd;
const Bytes = []const u8;
const A = std.mem.Allocator;
const os = @import("../fast/os_fast.zig");
const common = @import("../fast/command.zig");
const eq = common.eq;
const mem = std.mem;

pub fn isHttp(url: Bytes) bool {
    return mem.startsWith(u8, url, "http://") or mem.startsWith(u8, url, "https://");
}

pub fn post(a: A, io: Io, endpoint: Bytes, bytes: Bytes, id: Bytes) !void {
    const base = mem.trimEnd(u8, endpoint, "/");
    const url = try mem.concat(a, u8, &.{ if (isHttp(base)) "" else "http://", base, "/_deploy" });
    const uri = try std.Uri.parse(url);
    if (!eq(uri.path.percent_encoded, "/_deploy") or uri.query != null or uri.fragment != null or uri.user != null) {
        return error.InvalidEndpoint;
    }
    var client: std.http.Client = .{ .allocator = a, .io = io };
    defer client.deinit();
    var buf: [8192]u8 = undefined;
    var response = Io.Writer.fixed(&buf);
    const result = try client.fetch(.{
        .location = .{ .uri = uri },
        .method = .POST,
        .keep_alive = false,
        .payload = bytes,
        .response_writer = &response,
        .redirect_behavior = .unhandled,
        .extra_headers = &.{
            .{ .name = "Content-Type", .value = "application/octet-stream" },
        },
    });
    if (result.status != .ok) return error.AdmissionRejected;
    if (!eq(response.buffered(), id)) return error.InvalidAdmission;
}

fn resolve(io: Io, endpoint: Bytes) !Ip {
    const address = if (mem.startsWith(u8, endpoint, "udp://")) endpoint[6..] else endpoint;
    const sep = mem.findScalarLast(u8, address, ':') orelse return error.InvalidEndpoint;
    const port = try std.fmt.parseInt(u16, address[sep + 1 ..], 10);
    if (port == 0) return error.InvalidEndpoint;
    const host = mem.trim(u8, address[0..sep], "[]");
    if (Ip.parse(host, port)) |ip| return ip else |_| {}
    var results: [16]Io.net.HostName.LookupResult = undefined;
    var q: Io.Queue(Io.net.HostName.LookupResult) = .init(&results);
    try (try Io.net.HostName.init(host)).lookup(io, &q, .{ .port = port });
    while (q.getOne(io)) |item| switch (item) {
        .address => |ip| return ip,
        .canonical_name => continue,
    } else |e| return e;
}

const wire = @import("wire.zig");
pub const Stats = struct { sent: usize = 0, received: usize = 0, round_trips: usize = 0 };
const Peer = struct {
    io: Io,
    sock: Io.net.Socket,
    dest: Ip,
    stats: *Stats,
    buf: [wire.mtu + 1]u8 = undefined,

    pub fn exchange(p: *Peer, bytes: Bytes) !Bytes {
        const timeout: Io.Timeout = .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(4) } };
        const deadline = timeout.toDeadline(p.io);
        try p.sock.sendTimeout(p.io, &p.dest, bytes, deadline);
        p.stats.sent += bytes.len;
        const msg = try p.sock.receiveTimeout(p.io, &p.buf, deadline);
        if (!msg.from.eql(&p.dest)) return error.InvalidPeer;
        p.stats.received += msg.data.len;
        p.stats.round_trips += 1;
        return msg.data;
    }
};

pub fn submit(init: std.process.Init, endpoint: Bytes, bytes: Bytes, header_len: usize, id: [32]u8, full: bool) !Stats {
    const io = init.io;
    const path = os.lookupEnv(init.minimal.environ, "SC_IXTP_KEY_FILE") orelse return error.MissingTransportKey;
    var raw: [33]u8 = undefined;
    defer std.crypto.secureZero(u8, &raw);
    const key = try cwd().readFile(io, path, &raw);
    if (key.len != 32 or mem.allEqual(u8, key, 0)) return error.InvalidTransportKey;
    const dest = try resolve(io, endpoint);
    const local: Ip = switch (dest) {
        .ip4 => .{ .ip4 = .unspecified(0) },
        .ip6 => .{ .ip6 = .unspecified(0) },
    };
    var stats: Stats = .{};
    for (0..3) |attempt| {
        const sock = try local.bind(io, .{ .mode = .dgram, .protocol = .udp });
        defer sock.close(io);
        var peer: Peer = .{ .io = io, .sock = sock, .dest = dest, .stats = &stats };
        var nonce: [8]u8 = undefined;
        try io.randomSecure(&nonce);
        @import("protocol.zig").transfer(
            init.gpa,
            &peer,
            key[0..32].*,
            mem.readInt(u64, &nonce, .little),
            bytes,
            header_len,
            id,
            full,
        ) catch |e| switch (e) {
            error.Timeout => if (full or attempt == 2) return e else continue,
            else => return e,
        };
        return stats;
    }
    unreachable;
}
