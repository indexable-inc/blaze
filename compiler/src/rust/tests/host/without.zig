//! A script whose system library is not here: what is stored for checking only, and when nothing is.
const std = @import("std");
const host = @import("../../host/mod.zig");
const Unit = @import("../../package/units.zig").Unit;
const S = []const u8;
const Dir = std.Io.Dir;
const join = std.fs.path.join;
const mem = std.mem;

const Case = struct {
    a: mem.Allocator,
    root: S,
    base: S,
    records: Dir,
    said: S = "",
    executions: usize = 0,
    /// Names the compiler that remembers what it refused.
    by: ?u8 = null,
    /// Nobody makes the directory for the output.
    bare: bool = false,

    fn run(c: *Case, name: S, source: S, libraries: []const host.libraries.Library, replay: bool) !host.Output {
        const a = c.a;
        const t = std.testing;
        const src = try join(a, &.{ c.base, "package" });
        const out = try join(a, &.{ c.base, name });
        for ([_]S{ try join(a, &.{ src, "src" }), out }, [_]bool{ true, !c.bare }) |dir, make| {
            if (make) try Dir.cwd().createDirPath(t.io, dir);
        }
        const build = try join(a, &.{ src, "build.rs" });
        const lib = try join(a, &.{ src, "src", "lib.rs" });
        for ([_]S{ build, lib }, [_]S{ "fn main() { std::env::var(\"DOCS_RS\"); }", source }) |file, text| {
            try Dir.cwd().writeFile(t.io, .{ .sub_path = file, .data = text });
        }
        const env = [_]@import("../../package/model.zig").Env{
            .{ .name = "CASE", .value = name },
            .{ .name = "HOST", .value = "aarch64-apple-darwin" },
            .{ .name = "TARGET", .value = "aarch64-apple-darwin" },
        };
        const script = Unit{
            .package = .{ .dir = src, .name = "x-sys", .version = "1.0.0" },
            .target = .{ .name = "build", .path = "build.rs", .kind = .build },
            .crate_name = "build",
            .root = build,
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
        var target = script;
        target.target = .{ .name = "x_sys", .path = "src/lib.rs", .kind = .lib };
        target.root = lib;
        target.build_script = 0;
        const units = [_]Unit{ script, target };
        const keys = try host.modules.plan(a, t.io, units[0..1], &.{null});
        const shims = try join(a, &.{ c.root, "shims" });
        const image = host.Image{
            .module_id = keys[0],
            .run = host.modules.run(keys[0], &env, &.{}),
            .library = try join(a, &.{ c.root, "tool_fixture" }),
            .reads = &.{},
            .source = src,
            .program = .{ .script = .{ .zig = c.root, .shims = shims, .digest = @splat(0), .libraries = libraries } },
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
        var cache = host.Cache{
            .arena = a,
            .replay = replay,
            .store = c.records,
            .runner = .{
                .io = t.io,
                .worker = try join(a, &.{ c.root, "worker" }),
                .probes = if (c.by) |by|
                    .{ .io = t.io, .dir = c.records, .compiler = .{ .context = c, .answer = silent }, .by = @splat(by) }
                else
                    null,
            },
        };
        defer {
            c.said = cache.runner.diagnostic;
            c.executions = cache.executions;
        }
        return (try cache.execute(a, &units, &.{ true, false }, &.{ image, null }))[0].?;
    }

    fn silent(_: *anyopaque, _: mem.Allocator, _: host.probes.Question) anyerror!host.probes.Answer {
        return error.UnexpectedProbe;
    }
};

test "rust.host a script without its system library has an output for checking only" {
    const t = std.testing;
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const root = t.environ.getPosix("BLAZE_HOST_FIXTURE") orelse return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var records = t.tmpDir(.{});
    defer records.cleanup();
    // The fixture's own directory: the confinement opens only real paths.
    const base = try join(a, &.{ root, "without" });
    try Dir.cwd().deleteTree(t.io, base);
    var c: Case = .{ .a = a, .root = root, .base = base, .records = records.dir };
    errdefer std.debug.print("{s}\n", .{c.said});
    const plain = "#[cfg(feature = \"v2\")] pub fn f() {}";
    const have = [_]host.libraries.Library{.{ .name = "x", .version = "2.66", .libs = "-lx" }};

    const without = try c.run("library", plain, &.{}, false);
    try t.expectEqualDeep(@as([]const S, &.{"x >= 2.9"}), without.without);
    try t.expectEqualStrings("cargo:docs=1\n", without.stdout);
    try t.expectEqualDeep(without, try c.run("library", plain, &.{}, true));
    try t.expectEqual(0, c.executions);

    // Nothing of that is used once the library is there, and it is used again without it.
    try t.expectError(error.MissingHostTranscript, c.run("library", plain, &have, true));
    const whole = try c.run("library", plain, &have, false);
    try t.expectEqual(0, whole.without.len);
    try t.expectEqualStrings("-lx\npkg-config=0\ncargo:rustc-link-lib=x\ncargo:rustc-cfg=have_x\n", whole.stdout);
    try t.expect(!mem.eql(u8, &whole.digest, &without.digest));
    try t.expectEqualDeep(whole, try c.run("library", plain, &have, true));
    try t.expectEqual(1, (try c.run("library", plain, &.{}, true)).without.len);

    // Somebody changed the files of a run: a reader refuses them, and the script runs again.
    const left = try join(a, &.{ base, "library" });
    for ([_]enum { file, link, nothing }{ .file, .link, .nothing }) |change| {
        switch (change) {
            .file => try Dir.cwd().writeFile(t.io, .{ .sub_path = try join(a, &.{ left, "stray" }), .data = "x" }),
            .link => try Dir.cwd().symLink(t.io, "/etc/hosts", try join(a, &.{ left, "stray" }), .{}),
            .nothing => {
                try Dir.cwd().deleteTree(t.io, left);
                c.bare = true;
            },
        }
        defer c.bare = false;
        try t.expectError(error.ChangedHostOutput, c.run("library", plain, &have, true));
        try t.expectEqualDeep(whole, try c.run("library", plain, &have, false));
        try t.expectEqual(1, c.executions);
        try t.expectEqualDeep(whole, try c.run("library", plain, &have, true));
    }

    for ([_][3]S{
        .{ "library-cfg", plain, "it sets the cfg `have_x`" },
        .{ "library-fails", plain, "it fails too" },
        .{ "library", "#[cfg(have_x)] pub fn f() {}", "the crate reads the cfg `have_x`" },
    }) |refused| {
        // Twice: the first refusal leaves no record behind.
        for (0..2) |_| try t.expectError(error.MissingSystemLibrary, c.run(refused[0], refused[1], &.{}, false));
        try t.expect(mem.startsWith(u8, c.said, "x >= 2.9: "));
        try t.expect(mem.find(u8, c.said, refused[2]) != null);
        try t.expectError(error.MissingHostTranscript, c.run(refused[0], refused[1], &.{}, true));
        // The same compiler does not start it again, and another one does.
        for ([_]u8{ 1, 1, 2 }, [_]bool{ true, false, true }) |by, starts| {
            c.by = by;
            try t.expectError(error.MissingSystemLibrary, c.run(refused[0], refused[1], &.{}, false));
            try t.expectEqual(starts, c.executions != 0);
            try t.expect(mem.find(u8, c.said, refused[2]) != null);
        }
        c.by = null;
    }
}
