//! Build once with strict SFI and bind the verified IXTB1 digest to SCAP.
const std = @import("std");
const Io = std.Io;
const Ip = Io.net.IpAddress;
const cwd = Io.Dir.cwd;
const Bytes = []const u8;
const A = std.mem.Allocator;
const ws = @import("../sema/workspace/mod.zig");
const bundle = @import("../store/bundle.zig");
const cas = @import("../cas.zig");
const common = @import("common.zig");
const eq = common.eq;
const Key = std.crypto.sign.Ed25519.KeyPair;
const windows = @import("builtin").os.tag == .windows;
const Transport = enum { http, ixtp01 };

const Config = struct {
    app: ?Bytes = null,
    endpoint: ?Bytes = null,
    transport: ?Transport = null,
    protocols: bundle.IngressSet = .{ .ixtp01 = true },
    caps: bundle.CapLimits = .{ .fuel = 1000000, .memory_bytes = 64 << 20 },
    irreversible: bool = false,
    code: ?Bytes = null,
    isa: ?bundle.Isa = null,
    tv: ?[32]u8 = null,
    key: ?Bytes = null,
    out: ?Bytes = null,
    dry_run: bool = false,
    json: bool = false,

    fn set(c: *Config, name: Bytes, value: Bytes) !void {
        const Field = enum { app, endpoint, transport, protocols, fuel, memory_mb, cap_net, irreversible, rpc_mask, cas_prefix };
        var buf: [32]u8 = undefined;
        if (name.len > buf.len) return error.UnknownDeployOption;
        for (name, 0..) |b, i| buf[i] = if (b == '-') '_' else b;
        switch (std.meta.stringToEnum(Field, buf[0..name.len]) orelse return error.UnknownDeployOption) {
            .app => c.app = value,
            .endpoint => c.endpoint = value,
            .transport => c.transport = std.meta.stringToEnum(Transport, value) orelse return error.InvalidTransport,
            .protocols => {
                c.protocols = .{};
                var it = std.mem.splitScalar(u8, std.mem.trim(u8, value, "[]"), ',');
                while (it.next()) |s| {
                    const p = std.mem.trim(u8, s, " \t\"'");
                    if (eq(p, "http")) c.protocols.http = true else if (eq(p, "ixtp01")) c.protocols.ixtp01 = true else if (eq(p, "ws") or eq(p, "websocket")) c.protocols.websocket = true else if (eq(p, "webtransport")) c.protocols.webtransport = true else return error.InvalidProtocol;
                }
            },
            .fuel => c.caps.fuel = try std.fmt.parseInt(u64, value, 10),
            .memory_mb => c.caps.memory_bytes = try std.math.mul(u64, try std.fmt.parseInt(u64, value, 10), 1 << 20),
            .rpc_mask => c.caps.rpc_mask = try std.fmt.parseInt(u64, value, 0),
            .cas_prefix => {
                if (value.len != 16) return error.InvalidPrefix;
                _ = try std.fmt.hexToBytes(&c.caps.cas_prefix, value);
                c.caps.cas_prefix_bits = 64;
            },
            .cap_net => {
                if (value.len != 64) return error.InvalidPeer;
                var peer: [32]u8 = undefined;
                _ = try std.fmt.hexToBytes(&peer, value);
                c.caps.allow_net_peer = peer;
            },
            .irreversible => c.irreversible = if (eq(value, "true")) true else if (eq(value, "false")) false else return error.InvalidBoolean,
        }
    }

    fn metadata(c: *Config, a: A, io: Io, dir: Bytes, file: Bytes) !void {
        const path = try std.fs.path.join(a, &.{ dir, file });
        const data = cwd().readFileAlloc(io, path, a, .limited(4 << 20)) catch |e| switch (e) {
            error.FileNotFound => return,
            else => return e,
        };
        const standalone = eq(file, "blaze.toml");
        if (!standalone) {
            const pkg = (try @import("../front/manifest.zig").parse(a, data)).package;
            if (pkg.name.len != 0) c.app = pkg.name;
        }
        var active = standalone;
        var lines = std.mem.tokenizeScalar(u8, data, '\n');
        while (lines.next()) |raw| {
            const line = std.mem.trim(u8, raw[0 .. std.mem.findScalar(u8, raw, '#') orelse raw.len], " \t\r");
            if (line.len == 0) continue;
            if (line[0] == '[') {
                active = eq(line, "[package.metadata.blaze.deploy]") or (standalone and eq(line, "[deploy]"));
            } else if (active) {
                const sep = std.mem.findScalar(u8, line, '=') orelse return error.InvalidDeployMetadata;
                try c.set(std.mem.trim(u8, line[0..sep], " \t"), std.mem.trim(u8, line[sep + 1 ..], " \t\"'"));
            }
        }
    }
};

fn signingKey(a: A, io: Io, env: std.process.Environ, key: ?Bytes) !Key {
    const path = key orelse try std.fs.path.join(a, &.{ ws.lookupEnv(env, "HOME") orelse return error.MissingHome, ".blaze/keys/deploy.key" });
    var seed: [32]u8 = undefined;
    defer std.crypto.secureZero(u8, &seed);
    const data = cwd().readFileAlloc(io, path, a, .limited(65)) catch |e| blk: {
        if (e != error.FileNotFound or key != null) return e;
        var f = try cwd().createFileAtomic(io, path, .{ .make_path = true, .permissions = if (windows) .default_file else .fromMode(0o600) });
        defer f.deinit(io);
        try io.randomSecure(&seed);
        try f.file.writeStreamingAll(io, &seed);
        try f.file.sync(io);
        f.link(io) catch |err| switch (err) {
            error.PathAlreadyExists => break :blk try cwd().readFileAlloc(io, path, a, .limited(65)),
            else => return err,
        };
        return Key.generateDeterministic(seed);
    };
    defer std.crypto.secureZero(u8, data);
    if (data.len == 32) @memcpy(&seed, data) else {
        const hex = std.mem.trimEnd(u8, data, "\n");
        if (hex.len != 64) return error.InvalidSeed;
        _ = try std.fmt.hexToBytes(&seed, hex);
    }
    return Key.generateDeterministic(seed);
}

pub fn run(init: std.process.Init, args: []const Bytes, out: *Io.Writer) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    var flags: Config = .{};
    var pairs: std.ArrayList([2]Bytes) = .empty;
    var path: ?Bytes = null;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        const Flag = enum { dry, json, irreversible, key, out, code, isa, tv };
        const special = std.StaticStringMap(Flag).initComptime(.{
            .{ "--dry-run", .dry }, .{ "--json", .json }, .{ "--irreversible", .irreversible },
            .{ "--code", .code },   .{ "--isa", .isa },   .{ "--tv-cert", .tv },
            .{ "--key", .key },     .{ "--out", .out },
        });
        if (special.get(arg)) |flag| {
            switch (flag) {
                .dry => flags.dry_run = true,
                .json => flags.json = true,
                .irreversible => flags.irreversible = true,
                .code => flags.code = try common.nextValue(args, &i),
                .isa => flags.isa = std.meta.stringToEnum(bundle.Isa, try common.nextValue(args, &i)) orelse return error.InvalidIsa,
                .tv => {
                    const hex = try common.nextValue(args, &i);
                    if (hex.len != 64) return error.InvalidCertificateDigest;
                    var digest: [32]u8 = undefined;
                    _ = try std.fmt.hexToBytes(&digest, hex);
                    flags.tv = digest;
                },
                .key => flags.key = try common.nextValue(args, &i),
                .out => flags.out = try common.nextValue(args, &i),
            }
        } else if (std.mem.startsWith(u8, arg, "--")) {
            try pairs.append(a, .{ arg[2..], try common.nextValue(args, &i) });
        } else {
            if (path != null) return error.UnexpectedArgument;
            path = arg;
        }
    }
    if (flags.code != null and path != null) return error.UnexpectedArgument;
    if (flags.code == null and flags.isa != null) return error.IsaRequiresCode;
    const target = path orelse ".";
    var dir = if (ws.isSource(target)) std.fs.path.dirname(target) orelse "." else target;
    if (ws.isSource(target) and eq(std.fs.path.basename(dir), "src")) dir = std.fs.path.dirname(dir) orelse ".";
    var c: Config = .{};
    if (flags.code == null) {
        try c.metadata(a, io, dir, "Cargo.toml");
        try c.metadata(a, io, dir, "blaze.toml");
    }
    for (pairs.items) |pair| try c.set(pair[0], pair[1]);
    const app = c.app orelse if (flags.code) |file| std.fs.path.stem(file) else if (ws.isSource(target)) std.fs.path.stem(target) else std.fs.path.basename(try cwd().realPathFileAlloc(io, dir, a));
    try bundle.validateName(app);
    if (!flags.dry_run and c.endpoint == null) return error.MissingEndpoint;
    const x86 = @import("builtin").cpu.arch == .x86_64;
    var tv = flags.tv;
    const code = if (flags.code) |file| try cwd().readFileAlloc(io, file, a, .limited(bundle.max_code_len)) else blk: {
        var nonce: [16]u8 = undefined;
        io.random(&nonce);
        const tmp = try std.fmt.allocPrint(a, ".blaze-deploy-{s}", .{std.fmt.bytesToHex(nonce, .lower)});
        try cwd().createDir(io, tmp, if (windows) .default_dir else .fromMode(0o700));
        defer cwd().deleteTree(io, tmp) catch |e| std.log.err("cleanup {s}: {s}", .{ tmp, @errorName(e) });
        const code_path = try std.fs.path.join(a, &.{ tmp, "code" });
        const cert_path = try std.fs.path.join(a, &.{ tmp, "cert" });

        var grants: ?ws.UsingCapabilities = null;
        {
            const result = try @import("build_cmd.zig").emitBuild(init.gpa, io, out, .{
                .target = .{ .positional = target, .quiet = true },
                .silent = true,
                .stats = false,
                .sfi = true,
                .bti = true,
                .build_target = if (x86) .x86_64_sfi else .aarch64_macos,
                .out = code_path,
                .bundle = cert_path,
                .load = .{ .using_capabilities = &grants, .resolve_cargo_lock = true, .environ = init.minimal.environ, .compute_content_hashes = false },
            });
            if (result != 0) return result;
        }
        const g = grants orelse return error.MissingWorkspace;
        if ((!g.net and c.caps.allow_net_peer != null) or (!g.rpc and c.caps.rpc_mask != 0) or (!g.cas and c.caps.cas_prefix_bits != 0)) return error.UndeclaredCapability;
        if (tv == null) tv = cas.hashRaw(try cwd().readFileAlloc(io, cert_path, a, .limited(128 << 20)));
        break :blk try cwd().readFileAlloc(io, code_path, a, .limited(bundle.max_code_len));
    };
    const bytes = try bundle.DeployPackage.encode(a, code, .{
        .app_name = app,
        .protocols = c.protocols,
        .caps = c.caps,
        .isa = flags.isa orelse if (x86) .sfi_x86_64 else .sfi_aarch64,
        .tv_cert_digest = tv orelse bundle.keyedDomainHash("SC01-TV-CERT-v1", &.{&cas.hashRaw(code)}),
        .reversibility = if (c.irreversible or flags.irreversible) .irreversible else .idempotent,
    }, try signingKey(a, io, init.minimal.environ, flags.key));
    const m = (try bundle.DeployPackage.decode(bytes)).manifest;
    if (flags.out) |dest| {
        var f = try cwd().createFileAtomic(io, dest, .{ .replace = true });
        defer f.deinit(io);
        try f.file.writeStreamingAll(io, bytes);
        try f.replace(io);
    }
    const id = cas.formatHex(m.bundle_id);
    const val = cas.formatHex(m.val_id);
    if (!flags.dry_run) {
        const endpoint = c.endpoint.?;
        switch (c.transport orelse if (isHttp(endpoint)) Transport.http else Transport.ixtp01) {
            .http => try post(a, io, endpoint, bytes, &m.bundle_id),
            .ixtp01 => try submit(io, endpoint, bytes),
        }
    }
    var names: std.ArrayList(Bytes) = .empty;
    inline for (.{ "ixtp01", "http", "websocket", "webtransport" }) |name| if (@field(m.protocols, name)) {
        try names.append(a, if (eq(name, "websocket")) "ws" else name);
    };
    const peer = if (m.caps.allow_net_peer) |p| cas.formatHex(p) else null;
    const caps = .{ .fuel = m.caps.fuel, .memory_bytes = m.caps.memory_bytes, .cas_prefix = std.fmt.bytesToHex(m.caps.cas_prefix, .lower), .cas_prefix_bits = m.caps.cas_prefix_bits, .rpc_mask = m.caps.rpc_mask, .allow_net_peer = peer };
    if (flags.json) {
        try std.json.Stringify.value(.{ .app = m.app_name, .publisher_pubkey = &cas.formatHex(m.publisher_pubkey), .val_id = &val, .bundle_id = &id, .protocols = names.items, .caps = caps, .size_bytes = bytes.len, .reversibility = m.reversibility }, .{}, out);
        try out.writeByte('\n');
    } else try out.print("{s} {s}  size_bytes={d}\nval_id={s}\nbundle_id={s}\nprotocols={s}\ncaps={s}\n", .{ if (flags.dry_run) "Verified" else "Admitted", app, bytes.len, val, id, try std.mem.join(a, ",", names.items), try std.json.Stringify.valueAlloc(a, caps, .{}) });
    return 0;
}

fn isHttp(url: Bytes) bool {
    return std.mem.startsWith(u8, url, "http://") or std.mem.startsWith(u8, url, "https://");
}
fn post(a: A, io: Io, endpoint: Bytes, bytes: Bytes, id: Bytes) !void {
    const base = std.mem.trimEnd(u8, endpoint, "/");
    const url = try std.mem.concat(a, u8, &.{ if (isHttp(base)) "" else "http://", base, "/_deploy" });
    const uri = try std.Uri.parse(url);
    if (!eq(uri.path.percent_encoded, "/_deploy") or uri.query != null or uri.fragment != null or uri.user != null) return error.InvalidEndpoint;
    var client: std.http.Client = .{ .allocator = a, .io = io };
    defer client.deinit();
    var buf: [8192]u8 = undefined;
    var response = Io.Writer.fixed(&buf);
    const result = try client.fetch(.{ .location = .{ .uri = uri }, .method = .POST, .keep_alive = false, .payload = bytes, .response_writer = &response, .redirect_behavior = .unhandled, .extra_headers = &.{
        .{ .name = "Content-Type", .value = "application/octet-stream" },
    } });
    if (result.status != .ok) return error.AdmissionRejected;
    if (!eq(response.buffered(), id)) return error.InvalidAdmission;
}

fn resolve(io: Io, endpoint: Bytes) !Ip {
    const address = if (std.mem.startsWith(u8, endpoint, "udp://")) endpoint[6..] else endpoint;
    const sep = std.mem.findScalarLast(u8, address, ':') orelse return error.InvalidEndpoint;
    const port = try std.fmt.parseInt(u16, address[sep + 1 ..], 10);
    if (port == 0) return error.InvalidEndpoint;
    const host = std.mem.trim(u8, address[0..sep], "[]");
    if (Ip.parse(host, port)) |ip| return ip else |_| {}
    var results: [16]Io.net.HostName.LookupResult = undefined;
    var q: Io.Queue(Io.net.HostName.LookupResult) = .init(&results);
    try (try Io.net.HostName.init(host)).lookup(io, &q, .{ .port = port });
    while (q.getOne(io)) |item| switch (item) {
        .address => |ip| return ip,
        .canonical_name => continue,
    } else |e| return e;
}

// IXTP01 header, SC01, SCAP digest, offset and total length (LE).
// Admission echoes the session and digest with kind 10 and status zero.
const chunk = 1024;
const header = 52;
fn submit(io: Io, endpoint: Bytes, bytes: Bytes) !void {
    const dest = try resolve(io, endpoint);
    const local: Ip = switch (dest) {
        .ip4 => .{ .ip4 = .unspecified(0) },
        .ip6 => .{ .ip6 = .unspecified(0) },
    };
    const sock = try local.bind(io, .{ .mode = .dgram, .protocol = .udp });
    defer sock.close(io);
    const duration: Io.Timeout = .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(4) } };
    const deadline = duration.toDeadline(io);
    var frame: [60 + chunk]u8 = undefined;
    @memcpy(frame[0..10], "IXTP01\x01\x09\x00\x00");
    io.random(frame[12..16]);
    @memcpy(frame[16..20], "SC01");
    @memcpy(frame[20..header], &cas.hashRaw(bytes));
    std.mem.writeInt(u32, frame[56..60], @intCast(bytes.len), .little);
    var off: usize = 0;
    while (off < bytes.len) : (off += chunk) {
        const n = @min(chunk, bytes.len - off);
        std.mem.writeInt(u16, frame[10..12], @intCast(44 + n), .little);
        std.mem.writeInt(u32, frame[52..56], @intCast(off), .little);
        @memcpy(frame[60..][0..n], bytes[off..][0..n]);
        try sock.sendTimeout(io, &dest, frame[0 .. 60 + n], deadline);
    }
    var buf: [128]u8 = undefined;
    const msg = try sock.receiveTimeout(io, &buf, deadline);
    if (!msg.from.eql(&dest) or msg.data.len != 53 or !eq(msg.data[0..12], "IXTP01\x01\x0a\x00\x00\x25\x00") or !eq(msg.data[12..52], frame[12..52]) or msg.data[52] != 0) return error.InvalidAdmission;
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
        if (std.ascii.eqlIgnoreCase(h.name, "Host")) host = h.value.len != 0;
        if (std.ascii.eqlIgnoreCase(h.name, "Connection")) close = std.ascii.eqlIgnoreCase(h.value, "close");
        if (std.ascii.eqlIgnoreCase(h.name, "Content-Type")) content = eq(h.value, "application/octet-stream");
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

fn receiveUdp(sock: Io.net.Socket, buf: []u8) anyerror!usize {
    var frame: [1192]u8 = undefined;
    var used: usize = 0;
    while (true) {
        const msg = try sock.receive(testing.io, &frame);
        try testing.expect(msg.data.len > 60);
        try testing.expectEqualStrings("IXTP01\x01\x09\x00\x00", frame[0..10]);
        try testing.expectEqualStrings("SC01", frame[16..20]);
        try testing.expectEqual(msg.data.len - 16, std.mem.readInt(u16, frame[10..12], .little));
        try testing.expectEqual(used, std.mem.readInt(u32, frame[52..56], .little));
        const total = std.mem.readInt(u32, frame[56..60], .little);
        if (total > buf.len or used + msg.data.len - 60 > total) return error.TooLarge;
        @memcpy(buf[used..][0 .. msg.data.len - 60], msg.data[60..]);
        used += msg.data.len - 60;
        if (used == total) {
            try testing.expectEqualSlices(u8, &cas.hashRaw(buf[0..used]), frame[20..52]);
            _ = try bundle.DeployPackage.decode(buf[0..used]);
            frame[7] = 10;
            frame[10] = 37;
            frame[11] = 0;
            frame[52] = 0;
            try sock.send(testing.io, &msg.from, frame[0..53]);
            return used;
        }
    }
}

test "main.deploy signs .bl crate and verifies live HTTP and IXTP01 admission" {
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
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{ .sub_path = "src/main.bl", .data = "fn main() {}" });
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "example"
        \\version = "0.1.0"
        \\[package.metadata.blaze.deploy]
        \\fuel = 42
        \\memory_mb = 3
        \\protocols = ["http", "ws"]
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "seed", .data = &(@as([32]u8, @splat(9))) });
    const key = try std.fs.path.join(a, &.{ dir, "seed" });
    const dest = try std.fs.path.join(a, &.{ dir, "out.scap" });
    var out = Io.Writer.Allocating.init(a);
    const raw = try std.fs.path.join(a, &.{ dir, "raw.bin" });
    try tmp.dir.writeFile(io, .{ .sub_path = "raw.bin", .data = "\xc3" });
    try testing.expectEqual(0, try run(init, &.{ "--code", raw, "--isa", "sfi_x86_64", "--key", key, "--out", dest, "--dry-run", "--json" }, &out.writer));
    const signed = try bundle.DeployPackage.decode(try tmp.dir.readFileAlloc(io, "out.scap", a, .limited(8192)));
    try testing.expectEqualSlices(u8, "\xc3", signed.code);
    try testing.expectEqual(bundle.keyedDomainHash("SC01-TV-CERT-v1", &.{&signed.manifest.val_id}), signed.manifest.tv_cert_digest);
    const json = try std.json.parseFromSliceLeaky(struct { publisher_pubkey: Bytes }, a, out.written(), .{ .ignore_unknown_fields = true });
    try testing.expectEqualStrings(&cas.formatHex(signed.manifest.publisher_pubkey), json.publisher_pubkey);
    try testing.expectError(error.UndeclaredCapability, run(init, &.{ dir, "--dry-run", "--key", key, "--cap-net", "abababababababababababababababababababababababababababababababab" }, &out.writer));
    try tmp.dir.writeFile(io, .{ .sub_path = "src/main.bl", .data = "fn main(__cap_net: i64) { let net: i64 = __cap_net; }" });
    try testing.expectError(error.UndeclaredCapability, run(init, &.{ dir, "--dry-run", "--key", key, "--cap-net", "abababababababababababababababababababababababababababababababab" }, &out.writer));
    try tmp.dir.writeFile(io, .{ .sub_path = "src/main.bl", .data = "fn main() using (net: i64) {}" });
    try testing.expectEqual(0, try run(init, &.{ dir, "--dry-run", "--key", key, "--cap-net", "abababababababababababababababababababababababababababababababab" }, &out.writer));
    for ([_]Transport{ .http, .ixtp01 }) |transport| {
        var server = try loopback.listen(io, .{});
        defer server.deinit(io);
        const sock = try loopback.bind(io, .{ .mode = .dgram, .protocol = .udp });
        defer sock.close(io);
        var buf: [8192]u8 = undefined;
        const http = transport == .http;
        const endpoint = try std.fmt.allocPrint(a, "{s}://127.0.0.1:{d}", .{ if (http) "http" else "udp", if (http) server.socket.address.getPort() else sock.address.getPort() });
        var receiver = if (http) try io.concurrent(receiveHttp, .{ &server, &buf }) else try io.concurrent(receiveUdp, .{ sock, &buf });
        defer _ = receiver.cancel(io) catch {};
        try testing.expectEqual(0, try run(init, &.{ dir, "--key", key, "--out", dest, "--endpoint", endpoint, "--fuel", "123", "--cap-net", "abababababababababababababababababababababababababababababababab", "--json" }, &out.writer));
        const n = try receiver.await(io);
        const received = buf[0..n];
        try testing.expectEqualSlices(u8, try tmp.dir.readFileAlloc(io, "out.scap", a, .limited(buf.len)), received);
        const pkg = try bundle.DeployPackage.decode(received);
        try testing.expectEqual(cas.hashRaw(pkg.code), pkg.manifest.val_id);
        try testing.expectEqualDeep(bundle.IngressSet{ .http = true, .websocket = true }, pkg.manifest.protocols);
        try testing.expectEqualDeep(bundle.CapLimits{ .fuel = 123, .memory_bytes = 3 << 20, .allow_net_peer = @splat(0xab) }, pkg.manifest.caps);
    }
}
