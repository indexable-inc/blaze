//! A build script writes strings to another program. Types, reuse, the session
//! and readers cannot see its inputs. Each use belongs in the language.
//! Never add a build hook under another name.
const std = @import("std");
const graph = @import("mod.zig");
const m = @import("model.zig");
const S = m.S;

pub const Refusal = struct {
    file: S,
    rows: []const Row,

    pub const Row = struct {
        line: usize,
        directive: S,
        home: S,
    };

    fn render(r: Refusal, a: std.mem.Allocator) !S {
        var out = std.Io.Writer.Allocating.init(a);
        try out.writer.print("{s} is a build script. blaze-2027 packages cannot have build scripts.", .{r.file});
        for (r.rows) |row| try out.writer.print("\n  line {d}  {s}  {s}", .{ row.line, row.directive, row.home });
        return out.written();
    }
};

const host = "#[link(kind = \"host\")] on extern blocks for loader symbols";
const homes = [_]struct { S, S }{
    .{ "rustc-link-arg", host },
    .{ "rustc-cdylib-link-arg", host },
    .{ "rustc-env", "a constant, or env!(\"BLAZE_COMPILER_ABI\") for compiler identity" },
    .{ "OUT_DIR", "const fn over include_str! or include_bytes!" },
    .{ "rustc-cfg", "cfg or if const on target facts" },
    .{ "rustc-link-lib", "#[link] on the extern block" },
};

/// The package owns the script, even if the script's extension says Rust.
/// Source gives hints only. Missing hints can never permit execution.
pub fn check(c: *graph.Cache, dir: S, edition: m.Edition, targets: []const m.Target) !void {
    if (edition != .blaze2027) return;
    const name = for (targets) |target| {
        if (target.kind == .build) break target.path;
    } else return;
    const file = try std.fs.path.join(c.a, &.{ dir, name });
    const source: S = std.Io.Dir.cwd().readFileAlloc(c.io, file, c.a, .limited(4 << 20)) catch |err| blk: {
        if (err == error.Canceled or err == error.OutOfMemory) return err;
        break :blk "";
    };
    var rows: std.ArrayList(Refusal.Row) = .empty;
    var lines = std.mem.splitScalar(u8, source, '\n');
    var line: usize = 0;
    var seen: [homes.len]bool = @splat(false);
    while (lines.next()) |text| {
        line += 1;
        for (homes, 0..) |home, i| {
            if (seen[i] or std.mem.find(u8, text, home[0]) == null) continue;
            seen[i] = true;
            try rows.append(c.a, .{ .line = line, .directive = home[0], .home = home[1] });
        }
    }
    const refusal: Refusal = .{ .file = file, .rows = rows.items };
    c.script_refusal = refusal;
    c.clash = try refusal.render(c.a);
    return error.BuildScriptInBlaze2027;
}

test "rust.package rejects either script before scheduling even a dependency's host program" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]S{ "build.rs", "build.bl" }) |script| {
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
        var cache: graph.Cache = .{ .a = a, .io = t.io, .until = null, .src_dir = "", .index_dir = root };
        try tmp.dir.writeFile(t.io, .{ .sub_path = "project.bl", .data = "Project { .. }" });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "main.bl", .data = "fn main() { helper::run(); }" });
        try tmp.dir.createDirPath(t.io, "helper");
        try tmp.dir.writeFile(t.io, .{ .sub_path = "helper/lib.rs", .data = "pub fn run() {}" });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "helper/build.rs", .data = "fn main() {}" });
        const plan = try graph.plan(a, &cache, root, .own);
        try t.expectEqual(3, plan.len);
        try t.expect(plan[0].target.kind == .build and plan[0].host);
        try t.expectEqual(m.Edition.rust2024, plan[0].edition);
        try t.expectEqual(0, plan[1].build_script.?);
        try t.expectEqual(m.Edition.blaze2027, plan[2].edition);
        try tmp.dir.writeFile(t.io, .{ .sub_path = script, .data =
            \\fn main() {
            \\    println!("cargo:rustc-link-arg=-undefined");
            \\    println!("cargo:rustc-cdylib-link-arg=dynamic_lookup");
            \\    println!("cargo:rustc-env=X=1");
            \\    let out = env!("OUT_DIR");
            \\    println!("cargo:rustc-cfg=mac");
            \\    println!("cargo:rustc-link-lib=c");
            \\    panic!();
            \\}
        });
        try t.expectError(error.BuildScriptInBlaze2027, graph.plan(a, &cache, root, .own));
        const refusal = cache.script_refusal.?;
        try t.expectEqualStrings(script, std.fs.path.basename(refusal.file));
        try t.expectEqual(6, refusal.rows.len);
        for (refusal.rows, homes, 2..) |row, home, line| {
            try t.expectEqual(line, row.line);
            try t.expectEqualStrings(home[0], row.directive);
            try t.expect(std.mem.find(u8, cache.clash, row.home) != null);
        }
    }
}

test "rust.package a Cargo override cannot hide a Blaze script" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var cache: graph.Cache = .{ .a = a, .io = t.io, .until = null, .src_dir = "", .index_dir = root };
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "hidden"
        \\version = "1.0.0"
        \\edition = "blaze-2027"
        \\build = false
        \\[lib]
        \\path = "lib.rs"
        \\edition = "2021"
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "lib.rs", .data = "" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "build.bl", .data = "" });
    try t.expectError(error.BuildScriptInBlaze2027, graph.plan(a, &cache, root, .own));
    try t.expectEqual(0, cache.script_refusal.?.rows.len);
}
