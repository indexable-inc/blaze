//! Sign and send a prebuilt deploy package.
const std = @import("std");
const Io = std.Io;
const Ip = Io.net.IpAddress;
const cwd = Io.Dir.cwd;
const Bytes = []const u8;
const bundle = @import("../store/bundle.zig");
const cas = @import("../cas.zig");
const common = @import("../fast/command.zig");
const eq = common.eq;
const parse = @import("../deploy/args.zig");
const transport = @import("../deploy/transport.zig");
const ascii = std.ascii;

pub fn run(init: std.process.Init, args: []const Bytes, out: *Io.Writer) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const flags = parse.parse(args) catch |err| switch (err) {
        error.SourceDeployUnsupported => return common.diagnose(
            "deploy from source is not supported by the new compiler yet. Use --code FILE.",
            .{},
        ),
        else => return err,
    };
    const app = flags.app.?;
    const bytes = try @import("../deploy/artifact.zig").build(init, flags);
    const pkg = try bundle.DeployPackage.decode(bytes);
    const m = pkg.manifest;
    if (flags.out) |dest| {
        try @import("../store/publication.zig").write(io, cwd(), dest, &.{bytes}, .{});
    }
    const id = cas.formatHex(m.bundle_id);
    const val = cas.formatHex(m.val_id);
    var stats: ?transport.Stats = null;
    if (!flags.dry_run) {
        const endpoint = flags.endpoint.?;
        const mode = flags.transport orelse
            if (transport.isHttp(endpoint)) parse.Transport.http else parse.Transport.ixtp01;
        switch (mode) {
            .http => try transport.post(a, io, endpoint, bytes, &m.bundle_id),
            .ixtp01, .ixtp01_full => stats = try transport.submit(
                init,
                endpoint,
                bytes,
                bytes.len - pkg.code.len,
                m.bundle_id,
                mode == .ixtp01_full,
            ),
        }
    }
    var names: std.ArrayList(Bytes) = .empty;
    inline for (.{ "ixtp01", "http", "websocket", "webtransport" }) |name| {
        if (@field(m.protocols, name)) {
            try names.append(a, if (eq(name, "websocket")) "ws" else name);
        }
    }
    const peer = if (m.caps.allow_net_peer) |p| cas.formatHex(p) else null;
    const caps = .{
        .fuel = m.caps.fuel,
        .memory_bytes = m.caps.memory_bytes,
        .cas_prefix = std.fmt.bytesToHex(m.caps.cas_prefix, .lower),
        .cas_prefix_bits = m.caps.cas_prefix_bits,
        .rpc_mask = m.caps.rpc_mask,
        .allow_net_peer = peer,
    };
    if (flags.json) {
        try std.json.Stringify.value(
            .{
                .app = m.app_name,
                .publisher_pubkey = &cas.formatHex(m.publisher_pubkey),
                .val_id = &val,
                .bundle_id = &id,
                .protocols = names.items,
                .caps = caps,
                .size_bytes = bytes.len,
                .transfer = stats,
                .reversibility = m.reversibility,
            },
            .{},
            out,
        );
        try out.writeByte('\n');
    } else try out.print("{s} {s}  size_bytes={d}\nval_id={s}\nbundle_id={s}\nprotocols={s}\ncaps={s}\n", .{
        if (flags.dry_run) "Verified" else "Admitted",
        app,
        bytes.len,
        val,
        id,
        try std.mem.join(a, ",", names.items),
        try std.json.Stringify.valueAlloc(a, caps, .{}),
    });
    return 0;
}

const testing = std.testing;
const loopback: Ip = .{ .ip4 = .loopback(0) };

fn receiveHttp(server: *Io.net.Server, buf: []u8) anyerror!usize {
    const io = testing.io;
    const stream = try server.accept(io);
    defer stream.close(io);
    var rb: [4096]u8 = undefined;
    var wb: [1024]u8 = undefined;
    var reader = stream.reader(io, &rb);
    var writer = stream.writer(io, &wb);
    var http = std.http.Server.init(&reader.interface, &writer.interface);
    var r = try http.receiveHead();
    try testing.expectEqual(.POST, r.head.method);
    try testing.expectEqualStrings("/_deploy", r.head.target);
    var host = false;
    var close = false;
    var content = false;
    var it = r.iterateHeaders();
    while (it.next()) |h| {
        if (ascii.eqlIgnoreCase(h.name, "Host")) host = h.value.len != 0;
        if (ascii.eqlIgnoreCase(h.name, "Connection")) close = ascii.eqlIgnoreCase(h.value, "close");
        if (ascii.eqlIgnoreCase(h.name, "Content-Type")) content = eq(h.value, "application/octet-stream");
    }
    try testing.expect(content and host and close);
    const n = r.head.content_length orelse return error.MissingLength;
    if (n > buf.len) return error.TooLarge;
    var scratch: [512]u8 = undefined;
    try (try r.readerExpectContinue(&scratch)).readSliceAll(buf[0..n]);
    const pkg = try bundle.DeployPackage.decode(buf[0..n]);
    try r.respond(&pkg.manifest.bundle_id, .{ .keep_alive = false });
    return n;
}

test "deploy signs prebuilt code and verifies live HTTP admission" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = testing.io;
    var init: std.process.Init = undefined;
    init.arena = &arena;
    init.io = io;
    init.gpa = testing.allocator;
    init.minimal.environ = .empty;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(io, ".", a);
    try tmp.dir.writeFile(io, .{ .sub_path = "seed", .data = &(@as([32]u8, @splat(9))) });
    const key = try std.fs.path.join(a, &.{ dir, "seed" });
    const dest = try std.fs.path.join(a, &.{ dir, "out.scap" });
    var out = Io.Writer.Allocating.init(a);
    const raw = try std.fs.path.join(a, &.{ dir, "raw.bin" });
    try tmp.dir.writeFile(io, .{ .sub_path = "raw.bin", .data = "\xc3" });
    try testing.expectEqual(
        0,
        try run(
            init,
            &.{ "--code", raw, "--isa", "sfi_x86_64", "--key", key, "--out", dest, "--dry-run", "--json" },
            &out.writer,
        ),
    );
    const signed = try bundle.DeployPackage.decode(try tmp.dir.readFileAlloc(io, "out.scap", a, .limited(8192)));
    try testing.expectEqualSlices(u8, "\xc3", signed.code);
    try testing.expectEqual(
        bundle.keyedDomainHash("SC01-TV-CERT-v1", &.{&signed.manifest.val_id}),
        signed.manifest.tv_cert_digest,
    );
    const json = try std.json.parseFromSliceLeaky(struct {
        publisher_pubkey: Bytes,
    }, a, out.written(), .{ .ignore_unknown_fields = true });
    try testing.expectEqualStrings(&cas.formatHex(signed.manifest.publisher_pubkey), json.publisher_pubkey);
    {
        var server = try loopback.listen(io, .{});
        defer server.deinit(io);
        var buf: [8192]u8 = undefined;
        const endpoint = try std.fmt.allocPrint(a, "http://127.0.0.1:{d}", .{server.socket.address.getPort()});
        var receiver = try io.concurrent(receiveHttp, .{ &server, &buf });
        defer _ = receiver.cancel(io) catch {};
        try testing.expectEqual(
            0,
            try run(
                init,
                &.{
                    "--code",
                    raw,
                    "--isa",
                    "sfi_x86_64",
                    "--memory-mb",
                    "3",
                    "--protocols",
                    "http,ws",
                    "--key",
                    key,
                    "--out",
                    dest,
                    "--endpoint",
                    endpoint,
                    "--fuel",
                    "123",
                    "--cap-net",
                    "abababababababababababababababababababababababababababababababab",
                    "--json",
                },
                &out.writer,
            ),
        );
        const n = try receiver.await(io);
        const received = buf[0..n];
        try testing.expectEqualSlices(u8, try tmp.dir.readFileAlloc(io, "out.scap", a, .limited(buf.len)), received);
        const pkg = try bundle.DeployPackage.decode(received);
        try testing.expectEqual(cas.hashRaw(pkg.code), pkg.manifest.val_id);
        try testing.expectEqualDeep(bundle.IngressSet{ .http = true, .websocket = true }, pkg.manifest.protocols);
        try testing.expectEqualDeep(
            bundle.CapLimits{
                .fuel = 123,
                .cas_prefix_bits = 64,
                .memory_bytes = 3 << 20,
                .allow_net_peer = @splat(0xab),
            },
            pkg.manifest.caps,
        );
    }
}
