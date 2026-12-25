const std = @import("std");
const Bytes = []const u8;
const bundle = @import("../store/bundle.zig");
const common = @import("../fast/command.zig");
const eq = common.eq;
const fmt = std.fmt;
const mem = std.mem;
pub const Transport = enum { http, ixtp01, ixtp01_full };

pub const Config = struct {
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
        const Field = enum { app, endpoint, transport, protocols, fuel, memory_mb, cap_net, rpc_mask, cas_prefix };
        var buf: [32]u8 = undefined;
        if (name.len > buf.len) return error.UnknownDeployOption;
        for (name, 0..) |b, i| buf[i] = if (b == '-') '_' else b;
        switch (std.meta.stringToEnum(Field, buf[0..name.len]) orelse return error.UnknownDeployOption) {
            .app => c.app = value,
            .endpoint => c.endpoint = value,
            .transport => c.transport = std.meta.stringToEnum(Transport, value) orelse return error.InvalidTransport,
            .protocols => {
                c.protocols = .{};
                var it = mem.splitScalar(u8, mem.trim(u8, value, "[]"), ',');
                while (it.next()) |s| {
                    const p = mem.trim(u8, s, " \t\"'");
                    if (eq(p, "http")) {
                        c.protocols.http = true;
                    } else if (eq(p, "ixtp01")) {
                        c.protocols.ixtp01 = true;
                    } else if (eq(p, "ws") or eq(p, "websocket")) {
                        c.protocols.websocket = true;
                    } else if (eq(p, "webtransport")) {
                        c.protocols.webtransport = true;
                    } else {
                        return error.InvalidProtocol;
                    }
                }
            },
            .fuel => c.caps.fuel = try fmt.parseInt(u64, value, 10),
            .memory_mb => c.caps.memory_bytes = try std.math.mul(u64, try fmt.parseInt(u64, value, 10), 1 << 20),
            .rpc_mask => c.caps.rpc_mask = try fmt.parseInt(u64, value, 0),
            .cas_prefix => {
                if (value.len != 16) return error.InvalidPrefix;
                _ = try fmt.hexToBytes(&c.caps.cas_prefix, value);
            },
            .cap_net => {
                if (value.len != 64) return error.InvalidPeer;
                var peer: [32]u8 = undefined;
                _ = try fmt.hexToBytes(&peer, value);
                c.caps.allow_net_peer = peer;
            },
        }
    }
};

pub fn parse(args: []const Bytes) !Config {
    var flags: Config = .{};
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
                .isa => flags.isa = std.meta.stringToEnum(bundle.Isa, try common.nextValue(args, &i)) orelse
                    return error.InvalidIsa,
                .tv => {
                    const hex = try common.nextValue(args, &i);
                    if (hex.len != 64) return error.InvalidCertificateDigest;
                    var digest: [32]u8 = undefined;
                    _ = try fmt.hexToBytes(&digest, hex);
                    flags.tv = digest;
                },
                .key => flags.key = try common.nextValue(args, &i),
                .out => flags.out = try common.nextValue(args, &i),
            }
        } else if (mem.startsWith(u8, arg, "--")) {
            try flags.set(arg[2..], try common.nextValue(args, &i));
        } else {
            if (path != null) return error.UnexpectedArgument;
            path = arg;
        }
    }
    const file = flags.code orelse return error.SourceDeployUnsupported;
    if (path != null) return error.UnexpectedArgument;
    const app = flags.app orelse std.fs.path.stem(file);
    try bundle.validateName(app);
    if (!flags.dry_run and flags.endpoint == null) return error.MissingEndpoint;
    flags.app = app;
    return flags;
}

test "deploy refuses source before reading a workspace" {
    try std.testing.expectError(error.SourceDeployUnsupported, parse(&.{}));
    try std.testing.expectError(error.SourceDeployUnsupported, parse(&.{ "src/main.rs", "--dry-run" }));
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
