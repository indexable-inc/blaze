//! Build once with strict SFI and bind the verified IXTB1 digest to SCAP.
const std = @import("std");
const Io = std.Io;
const cwd = Io.Dir.cwd;
const Bytes = []const u8;
const A = std.mem.Allocator;
const ws = @import("../sema/workspace/mod.zig");
const bundle = @import("../store/bundle.zig");
const cas = @import("../cas.zig");
const Key = std.crypto.sign.Ed25519.KeyPair;
const windows = @import("builtin").os.tag == .windows;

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

pub fn build(init: std.process.Init, c: @import("args.zig").Config, out: *Io.Writer) !Bytes {
    const a = init.arena.allocator();
    const io = init.io;
    const x86 = @import("builtin").cpu.arch == .x86_64;
    var tv = c.tv;
    const code = if (c.code) |file| try cwd().readFileAlloc(io, file, a, .limited(bundle.max_code_len + 1)) else blk: {
        var nonce: [16]u8 = undefined;
        io.random(&nonce);
        const tmp = try std.fmt.allocPrint(a, ".blaze-deploy-{s}", .{std.fmt.bytesToHex(nonce, .lower)});
        try cwd().createDir(io, tmp, if (windows) .default_dir else .fromMode(0o700));
        defer cwd().deleteTree(io, tmp) catch |e| std.log.err("cleanup {s}: {s}", .{ tmp, @errorName(e) });
        const code_path = try std.fs.path.join(a, &.{ tmp, "code" });
        const cert_path = try std.fs.path.join(a, &.{ tmp, "cert" });

        var grants: ?ws.UsingCapabilities = null;
        {
            const result = try @import("../cli/build_cmd.zig").emitBuild(init.gpa, io, out, .{
                .target = .{ .positional = c.target, .quiet = true },
                .silent = true,
                .stats = false,
                .sfi = true,
                // Strict IXTB with the relay ABI. Its AArch64 verifier requires
                // the Guard4GiB prologue and checked exits at fixed offsets.
                .bti = false,
                .build_target = if (x86) .x86_64_sfi else .aarch64_macos,
                .out = code_path,
                .bundle = cert_path,
                .load = .{ .using_capabilities = &grants, .resolve_cargo_lock = true, .environ = init.minimal.environ, .compute_content_hashes = false },
            });
            if (result != 0) return error.CompilationFailed;
        }
        const g = grants orelse return error.MissingWorkspace;
        if ((!g.net and c.caps.allow_net_peer != null) or (!g.rpc and c.caps.rpc_mask != 0) or (!g.cas and c.explicit_prefix)) return error.UndeclaredCapability;
        if (tv == null) tv = cas.hashRaw(try cwd().readFileAlloc(io, cert_path, a, .limited(128 << 20)));
        break :blk try cwd().readFileAlloc(io, code_path, a, .limited(bundle.max_code_len + 1));
    };
    return bundle.DeployPackage.encode(a, code, .{
        .app_name = c.app.?,
        .protocols = c.protocols,
        .caps = c.caps,
        .isa = c.isa orelse if (x86) .sfi_x86_64 else .sfi_aarch64,
        .tv_cert_digest = tv orelse bundle.keyedDomainHash("SC01-TV-CERT-v1", &.{&cas.hashRaw(code)}),
        .reversibility = if (c.irreversible) .irreversible else .idempotent,
    }, try signingKey(a, io, init.minimal.environ, c.key));
}

test "deploy standalone app.bl binds verified strict SFI without --code" {
    const t = std.testing;
    const args = @import("args.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var init: std.process.Init = undefined;
    init.arena = &arena;
    init.io = io;
    init.gpa = t.allocator;
    init.minimal.environ = .empty;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "app.bl", .data = "fn main() {}" });
    try tmp.dir.writeFile(io, .{ .sub_path = "seed", .data = &(@as([32]u8, @splat(9))) });
    const path = try tmp.dir.realPathFileAlloc(io, "app.bl", a);
    const key = try tmp.dir.realPathFileAlloc(io, "seed", a);
    var out = Io.Writer.Allocating.init(a);
    const config = try args.parse(init, &.{ path, "--dry-run", "--key", key });
    const pkg = try bundle.DeployPackage.decode(try build(init, config, &out.writer));
    try t.expectEqualStrings("app", pkg.manifest.app_name);
    try t.expectEqual(64, pkg.manifest.caps.cas_prefix_bits);
    try t.expectEqual(cas.hashRaw(pkg.code), pkg.manifest.val_id);
    try t.expect(!cas.idEql(bundle.keyedDomainHash("SC01-TV-CERT-v1", &.{&pkg.manifest.val_id}), pkg.manifest.tv_cert_digest));
    const restricted = try args.parse(init, &.{ path, "--dry-run", "--key", key, "--cas-prefix", "0000000000000000" });
    try t.expectError(error.UndeclaredCapability, build(init, restricted, &out.writer));
}
