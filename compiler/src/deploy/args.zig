const std = @import("std");
const Io = std.Io;
const cwd = Io.Dir.cwd;
const Bytes = []const u8;
const A = std.mem.Allocator;
const ws = @import("../sema/workspace/mod.zig");
const bundle = @import("../store/bundle.zig");
const common = @import("../cli/common.zig");
const eq = common.eq;
pub const Transport = enum { http, ixtp01, ixtp01_full };

pub const Config = struct {
    target: Bytes = ".",
    explicit_prefix: bool = false,
    app: ?Bytes = null,
    endpoint: ?Bytes = null,
    transport: ?Transport = null,
    protocols: bundle.IngressSet = .{ .ixtp01 = true },
    caps: bundle.CapLimits = .{ .fuel = 1000000, .memory_bytes = 64 << 20, .cas_prefix_bits = 64 },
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
                c.explicit_prefix = true;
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
pub fn parse(init: std.process.Init, args: []const Bytes) !Config {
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
    var c = flags;
    c.target = target;
    if (flags.code == null and flags.tv != null) return error.CertificateRequiresCode;
    if (flags.code == null) {
        try c.metadata(a, io, dir, "Cargo.toml");
        try c.metadata(a, io, dir, "blaze.toml");
    }
    for (pairs.items) |pair| try c.set(pair[0], pair[1]);
    const app = c.app orelse if (flags.code) |file| std.fs.path.stem(file) else if (ws.isSource(target)) std.fs.path.stem(target) else std.fs.path.basename(try cwd().realPathFileAlloc(io, dir, a));
    try bundle.validateName(app);
    if (!flags.dry_run and c.endpoint == null) return error.MissingEndpoint;
    c.app = app;
    c.irreversible = c.irreversible or flags.irreversible;
    return c;
}

// A prefix is an authorization scope. Two ValIds sharing its first 64
// bits share access, but remain distinct objects keyed by all 256 bits.
test "deploy CAS prefix collision shares scope, never object identity" {
    const t = std.testing;
    const defaults: Config = .{};
    try t.expectEqual(64, defaults.caps.cas_prefix_bits);
    var first: [32]u8 = @splat(0);
    first[31] = 1;
    var second = first;
    second[31] = 2;
    var child = defaults.caps;
    child.cas_prefix = first[0..8].*;
    _ = try defaults.caps.attenuate(child);
    child.cas_prefix = second[0..8].*;
    _ = try defaults.caps.attenuate(child);
    const cas = @import("../cas.zig");
    try t.expect(!cas.idEql(first, second));
    child.cas_prefix[7] = 1;
    try t.expectError(error.CapabilityEscalation, defaults.caps.attenuate(child));
}
