//! Sign a prebuilt deploy package.
const std = @import("std");
const Io = std.Io;
const cwd = Io.Dir.cwd;
const Bytes = []const u8;
const A = std.mem.Allocator;
const os = @import("../fast/os_fast.zig");
const bundle = @import("../store/bundle.zig");
const cas = @import("../cas.zig");
const Key = std.crypto.sign.Ed25519.KeyPair;
const windows = @import("builtin").os.tag == .windows;

fn signingKey(a: A, io: Io, env: std.process.Environ, key: ?Bytes) !Key {
    const path = key orelse
        try std.fs.path.join(
            a,
            &.{ os.lookupEnv(env, "HOME") orelse return error.MissingHome, ".blaze/keys/deploy.key" },
        );
    var seed: [32]u8 = undefined;
    defer std.crypto.secureZero(u8, &seed);
    const data = cwd().readFileAlloc(io, path, a, .limited(65)) catch |e| blk: {
        if (e != error.FileNotFound or key != null) return e;
        var f = try cwd().createFileAtomic(io, path, .{
            .make_path = true,
            .permissions = if (windows) .default_file else .fromMode(0o600),
        });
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

pub fn build(init: std.process.Init, c: @import("args.zig").Config) !Bytes {
    const a = init.arena.allocator();
    const io = init.io;
    const x86 = @import("builtin").cpu.arch == .x86_64;
    const code = try cwd().readFileAlloc(
        io,
        c.code orelse return error.SourceDeployUnsupported,
        a,
        .limited(bundle.max_code_len + 1),
    );
    return bundle.DeployPackage.encode(a, code, .{
        .app_name = c.app.?,
        .protocols = c.protocols,
        .caps = c.caps,
        .isa = c.isa orelse if (x86) .sfi_x86_64 else .sfi_aarch64,
        .tv_cert_digest = c.tv orelse bundle.keyedDomainHash("SC01-TV-CERT-v1", &.{&cas.hashRaw(code)}),
        .reversibility = if (c.irreversible) .irreversible else .idempotent,
    }, try signingKey(a, io, init.minimal.environ, c.key));
}
