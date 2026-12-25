//! What a script reaches of the package whose metadata it gets.
const std = @import("std");
const host = @import("../../host/mod.zig");
const Env = @import("../../package/model.zig").Env;
const Unit = @import("../../package/units.zig").Unit;
const corpus = @import("../../package/corpus.zig");
const S = []const u8;
const Dir = std.Io.Dir;
const join = std.fs.path.join;

test "rust.host a script reads what the checksum of a granted package covers, and writes none of it" {
    const t = std.testing;
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const root = t.environ.getPosix("BLAZE_HOST_FIXTURE") orelse return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // The fixture's own directory: the confinement opens only real paths.
    const base = try join(a, &.{ root, "granted" });
    try Dir.cwd().deleteTree(t.io, base);
    const granted: host.Published = .{
        .dir = try join(a, &.{ base, "src", "near-1.0.0" }),
        .checksum = try corpus.sample(a, t.io, base, "near-1.0.0"),
    };
    _ = try corpus.sample(a, t.io, base, "far-1.0.0");
    const header = try join(a, &.{ granted.dir, "include", "x.h" });
    const src = try join(a, &.{ base, "app" });
    try Dir.cwd().createDirPath(t.io, src);
    try Dir.cwd().writeFile(t.io, .{ .sub_path = try join(a, &.{ src, "build.rs" }), .data = "fn main() {}" });
    const shims = try join(a, &.{ root, "shims" });
    const extra = try join(a, &.{ granted.dir, "secret" });
    const Case = struct { what: S, path: S, published: []const host.Published = &.{}, says: ?S = null };
    const own = [_]host.Published{granted};
    for ([_]Case{
        .{ .what = "read", .path = header, .published = &own, .says = "read 0\n" },
        .{ .what = "write", .path = header, .published = &own, .says = "write 1\n" },
        .{ .what = "write", .path = try join(a, &.{ granted.dir, "new" }), .published = &own, .says = "write 1\n" },
        // Beside it, and above it.
        .{
            .what = "read",
            .path = try join(a, &.{ base, "src", "far-1.0.0", "include", "x.h" }),
            .published = &own,
            .says = "read 1\n",
        },
        .{
            .what = "read",
            .path = try join(a, &.{ base, "crates", "near-1.0.0.crate" }),
            .published = &own,
            .says = "read 1\n",
        },
        .{ .what = "read", .path = try join(a, &.{ base, "src" }), .published = &own, .says = "read 1\n" },
        // As for a package from a path, which has no checksum.
        .{ .what = "read", .path = header, .says = "read 1\n" },
        // A link in the output to the header, as cxx-build makes it, and then the C compiler.
        .{ .what = "escape", .path = header, .published = &own },
        .{ .what = "read", .path = extra, .published = &own },
    }, 0..) |case, i| {
        const out = try join(a, &.{ base, try std.fmt.allocPrint(a, "out{d}", .{i}) });
        try Dir.cwd().createDirPath(t.io, out);
        const env = [_]Env{
            .{ .name = "CASE", .value = case.what },
            .{ .name = "SECRET", .value = case.path },
            .{ .name = "HOST", .value = "aarch64-apple-darwin" },
            .{ .name = "TARGET", .value = "aarch64-apple-darwin" },
        };
        const unit = Unit{
            .package = .{ .dir = src, .name = "app", .version = "1.0.0" },
            .target = .{ .name = "build", .path = "build.rs", .kind = .build },
            .crate_name = "build",
            .root = try join(a, &.{ src, "build.rs" }),
            .edition = .rust2021,
            .features = &.{},
            .cfgs = &.{},
            .env = &.{},
            .run_env = &env,
            .dependencies = &.{},
            .build_script = null,
            .host = true,
            .harness = false,
        };
        const id = (try host.modules.plan(a, t.io, &.{unit}, &.{null}))[0];
        const zig = std.fs.path.dirname(t.environ.getPosix("BLAZE_HOST_ZIG").?).?;
        const image = host.Image{
            .module_id = id,
            .run = host.modules.run(id, &env, &.{}),
            .library = try join(a, &.{ root, "tool_fixture" }),
            .reads = &.{},
            .published = case.published,
            .source = src,
            .program = .{ .script = .{ .zig = zig, .shims = shims, .digest = @splat(0) } },
            .runtime = .{
                .path = shims,
                .out_dir = out,
                .cargo = shims,
                .rustc_probe = shims,
                .rustdoc = shims,
                .jobs = 1,
                .debug_info = true,
                .opt_level = .@"0",
                .profile = .debug,
                .rustflags = &.{},
            },
        };
        var cache = host.Cache{ .arena = a, .runner = .{ .io = t.io, .worker = try join(a, &.{ root, "worker" }) } };
        errdefer std.debug.print("{s} {s}: {s}\n", .{ case.what, case.path, cache.runner.diagnostic });
        const listed = !std.mem.eql(u8, case.path, extra);
        if (!listed) try Dir.cwd().writeFile(t.io, .{ .sub_path = extra, .data = "" });
        const ran = cache.execute(a, &.{unit}, &.{true}, &.{image});
        if (!listed) {
            try t.expectError(error.UnlistedPackageFile, ran);
            try t.expectEqualStrings(extra, cache.runner.diagnostic);
            continue;
        }
        const said = (try ran)[0].?.stdout;
        if (case.says) |want| {
            try t.expectEqualStrings(want, said);
        } else {
            try t.expect(std.mem.endsWith(u8, said, "cc=0\n"));
        }
    }
}
