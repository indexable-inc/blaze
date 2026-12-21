const std = @import("std");
const testing = std.testing;
const lexer = @import("../lexer.zig");
const macro = @import("../macro/mod.zig");
const Workspace = @import("../../sema/workspace/mod.zig").Workspace;

const script_patches = @import("../build_script_patches.zig");

pub fn patchVersions() !void {
    const lookup = script_patches.lookupBuildScriptCfgs;
    const target = "x86_64-unknown-linux-gnu";
    const Case = struct { []const u8, []const u8, []const u8, []const u8 };
    for ([_]Case{
        .{ "libc", "0.2.177", "0.2.191", "0.2.188" },
        .{ "serde", "1.0.228", "1.0.229", "1.0.227" },
        .{ "serde_core", "1.0.228", "1.0.229", "1.0.230" },
        .{ "serde_json", "1.0.140", "1.0.154", "1.0.155" },
        .{ "anyhow", "1.0.104", "1.0.105", "1.0.103" },
        .{ "thiserror", "1.0.69", "2.0.21", "2.0.17" },
        .{ "proc-macro2", "1.0.101", "1.0.107", "1.0.108" },
        .{ "quote", "1.0.41", "1.0.47", "1.0.40" },
        .{ "semver", "1.0.20", "1.0.26", "1.0.27" },
        .{ "parking_lot_core", "0.9.11", "0.9.12", "0.10.11" },
        .{ "crossbeam-utils", "0.8.21", "0.8.23", "0.8.22" },
        .{ "crossbeam-deque", "0.8.8", "0.8.8", "0.8.9" },
        .{ "crossbeam-epoch", "0.9.21", "0.9.21", "0.9.20" },
        .{ "zmij", "1.0.23", "1.0.23", "1.0.24" },
        .{ "encoding_rs", "0.8.44", "0.8.44", "0.8.43" },
    }) |case| {
        const name, const first, const last, const rejected = case;
        try testing.expect(lookup(name, first, target, .{}) != null);
        try testing.expect(lookup(name, last, target, .{}) != null);
        try testing.expect(lookup(name, rejected, target, .{}) == null);
        try testing.expect(lookup(name, first, target, .{ .disable_all = true }) == null);
    }
    for ([_][]const u8{ "", "1.0", "1.0.0228", "1.0.228-rc.1", "1.0.228+local", "1.0.228.0", "2.0.228" }) |version| {
        try testing.expect(lookup("serde", version, target, .{}) == null);
    }
    try testing.expect(lookup("unknown", "1.0.228", target, .{}) == null);
    try testing.expect(lookup("crossbeam-utils", "0.8.23", "x86_64-unknown-linux-gnutsan", .{}) == null);
}

pub fn emittedCfg() !void {
    const lookup = script_patches.lookupBuildScriptCfgs;
    const target = "x86_64-unknown-linux-gnu";
    try testing.expectEqualStrings("freebsd12", lookup("libc", "0.2.189", target, .{}).?[0]);
    try testing.expectEqualStrings("linux_time_bits64", lookup("libc", "0.2.190", target, .{}).?[0]);
    try testing.expectEqual(0, lookup("libc", "0.2.190", "aarch64-apple-darwin", .{}).?.len);
    try testing.expectEqualStrings("if_docsrs_then_no_serde_core", lookup("serde", "1.0.228", target, .{}).?[0]);
    try testing.expectEqualStrings("fast_arithmetic=\"64\"", lookup("serde_json", "1.0.150", "wasm32-unknown-unknown", .{}).?[0]);
    try testing.expectEqual(0, lookup("semver", "1.0.23", target, .{}).?.len);
}

pub fn optOuts() !void {
    const lookup = script_patches.lookupBuildScriptCfgs;
    const target = "x86_64-unknown-linux-gnu";
    const policy: script_patches.PatchPolicy = .{ .disabled_crates = &.{ "serde_json", "libc", "crossbeam-utils" } };
    try testing.expect(lookup("serde-json", "1.0.140", target, .{}) != null);
    try testing.expect(lookup("serde-json", "1.0.140", target, policy) == null);
    try testing.expect(lookup("libc", "0.2.177", target, policy) == null);
    try testing.expect(lookup("crossbeam_utils", "0.8.21", target, policy) == null);
    try testing.expect(lookup("crossbeam-epoch", "0.9.21", target, policy) != null);
    try testing.expect(lookup("serde", "1.0.228", target, policy) != null);
    const single: script_patches.PatchPolicy = .{ .disabled_crates = &.{"serde"} };
    try testing.expect(lookup("serde", "1.0.228", target, single) == null);
    try testing.expect(lookup("serde_core", "1.0.228", target, single) != null);
}

pub fn patchOptions() !void {
    var opts = try @import("../../cli/common.zig").PatchOptions.init("serde_json, libc");
    const args = [_][]const u8{ "--disable-patch=serde", "--disable-patch", "crossbeam_utils", "--disable-patch=serde-json" };
    var i: usize = 0;
    while (i < args.len) : (i += 1) try testing.expect(try opts.consume(&args, &i));
    try testing.expectEqual(4, opts.policy().disabled_crates.len);
    for ([_][]const u8{ "serde-json", "libc", "serde", "crossbeam-utils" }) |name| try testing.expect(opts.policy().disabled(name));
    try testing.expect(!opts.policy().disabled("serde_core"));
    i = 0;
    try testing.expect(try opts.consume(&.{"--no-patches"}, &i));
    try testing.expect(opts.policy().disabled("serde_core"));
}

pub fn moduleSelection() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "consumer"
        \\version = "1.0.0"
        \\[dependencies]
        \\serde_json = { path = "serde_json" }
        \\libc = { path = "libc" }
    });
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data = "" });
    inline for (.{ "serde_json", "libc" }, .{ "1.0.154", "0.2.191" }, .{ "fast_arithmetic=\"64\"", "linux_time_bits64" }) |name, version, cfg| {
        try tmp.dir.createDirPath(io, name ++ "/src");
        try tmp.dir.writeFile(io, .{ .sub_path = name ++ "/Cargo.toml", .data = "[package]\nname = \"" ++ name ++ "\"\nversion = \"" ++ version ++ "\"\n" });
        try tmp.dir.writeFile(io, .{ .sub_path = name ++ "/src/lib.rs", .data = "#[cfg(" ++ cfg ++ ")] mod selected;" });
        try tmp.dir.writeFile(io, .{ .sub_path = name ++ "/src/selected.rs", .data = "pub struct Selected;" });
    }
    const path = try tmp.dir.realPathFileAlloc(io, "src/lib.rs", gpa);
    defer gpa.free(path);
    for ([_]script_patches.PatchPolicy{ .{}, .{ .disabled_crates = &.{"serde-json"} }, .{ .disable_all = true } }) |policy| {
        var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .target = "x86_64-unknown-linux-gnu", .patch_policy = policy });
        defer ws.deinit(gpa);
        try testing.expectEqual(3, ws.crates.len);
        inline for (.{ "serde_json", "libc" }) |name| {
            var selected = false;
            for (ws.files.items(.path)) |sym| {
                if (std.mem.endsWith(u8, ws.interner.get(sym), "/" ++ name ++ "/src/selected.rs")) selected = true;
            }
            try testing.expectEqual(!policy.disabled(name), selected);
        }
    }
}

const runner = @import("../build_script_runner.zig");
const build_source =
    \\use std::{env, fs, path::Path, process::Command};
    \\fn main() {
    \\    let os = env::var("CARGO_CFG_TARGET_OS").unwrap();
    \\    if os == "linux" { println!("cargo:rustc-cfg=linux_build"); }
    \\    let output = Command::new("rustc").arg("--version").output().unwrap();
    \\    let version = String::from_utf8(output.stdout).unwrap();
    \\    if version.starts_with("rustc ") { println!("cargo::rustc-cfg=has_version"); }
    \\    println!("cargo:rustc-env=BUILD_VALUE=a=b");
    \\    println!("cargo::rerun-if-changed=input.txt");
    \\    let out_dir = env::var("OUT_DIR").unwrap();
    \\    fs::write(Path::new(&out_dir).join("foo.rs"), "pub const ANSWER: usize = 42;").unwrap();
    \\}
;
fn packageEnv(a: std.mem.Allocator, version: []const u8) ![]const []const u8 {
    return @import("../package_env.zig").values(a, "/w/producer/Cargo.toml", @import("../manifest.zig").PackageInfo{ .name = "producer", .version = version });
}

const include_source =
    \\include!(concat!(env!("OUT_DIR"), "/foo.rs"));
;

pub fn environmentReads() !void {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var cache: runner.Cache = .{};
    const source =
        \\fn main() {
        \\    let minor = std::env::var("CARGO_PKG_VERSION_MINOR").unwrap();
        \\    println!("cargo::rustc-env=MINOR={minor}");
        \\}
    ;
    const first = try cache.run(a, source, .{ .package = try packageEnv(a, "1.2.3") });
    const same = try cache.run(a, source, .{ .package = try packageEnv(a, "1.2.4") });
    const changed = try cache.run(a, source, .{ .package = try packageEnv(a, "1.3.0-pre+build") });
    try testing.expect(same.hit and !changed.hit);
    try testing.expectEqualStrings("2", first.env.rustc_env.get("MINOR").?);
    try testing.expectEqualStrings("3", changed.env.rustc_env.get("MINOR").?);
    try testing.expectError(error.InvalidOutputPath, cache.run(a,
        \\fn main() { std::fs::write("/__blaze_ram_out__/../bad.rs", "bad").unwrap(); }
    , .{}));
    try testing.expectError(error.MissingVirtualFile, macro.MacroEngine.expandSource(a, include_source, &.{}, .{ .out_dir = &first.env.files }));
}

pub fn observedInputs() !void {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const producer = try packageEnv(alloc, "1.0.0");
    var cache: runner.Cache = .{};
    const t0 = std.Io.Clock.Timestamp.now(testing.io, .boot);
    const cold = try cache.run(alloc, build_source, .{ .package = producer, .target = "x86_64-unknown-linux-gnu", .vars = &.{.{ .key = "CARGO_CFG_TARGET_OS", .value = "linux" }}, .files = &.{.{ .key = "input.txt", .value = "a" }} });
    const t1 = std.Io.Clock.Timestamp.now(testing.io, .boot);
    const warm = try cache.run(alloc, build_source, .{ .package = producer, .target = "x86_64-unknown-linux-gnu", .vars = &.{ .{ .key = "CARGO_CFG_TARGET_OS", .value = "linux" }, .{ .key = "UNREAD", .value = "ignored" } }, .files = &.{.{ .key = "input.txt", .value = "a" }} });
    const t2 = std.Io.Clock.Timestamp.now(testing.io, .boot);
    const cold_ns: f64 = @floatFromInt(t0.durationTo(t1).raw.nanoseconds);
    const warm_ns: f64 = @floatFromInt(t1.durationTo(t2).raw.nanoseconds);
    std.debug.print("\n[build.rs] cold {d:.3}us cached {d:.3}us\n", .{ cold_ns / 1e3, warm_ns / 1e3 });
    try testing.expect(!cold.hit and warm.hit);
    try testing.expectEqualDeep(cold.env.key, warm.env.key);
    const env = warm.env;
    try testing.expectEqual(4, env.stdout.items.len);
    try testing.expectEqual(2, env.cfgs.items.len);
    try testing.expectEqualStrings("linux_build", env.cfgs.items[0]);
    try testing.expectEqualStrings("has_version", env.cfgs.items[1]);
    try testing.expectEqualStrings("a=b", env.rustc_env.get("BUILD_VALUE").?);
    try testing.expectEqualStrings("input.txt", env.rerun.items[0]);
    const generated = env.files.get("foo.rs") orelse return error.MissingOutput;
    try testing.expectEqualStrings("pub const ANSWER: usize = 42;", generated);
    const expanded = try macro.MacroEngine.expandSource(alloc, include_source, &.{}, .{ .out_dir = &env.files }) orelse return error.MissingExpansion;
    const want = try lexer.lex(alloc, generated);
    const got = try lexer.lex(alloc, expanded);
    try testing.expectEqual(want.tokens.len, got.tokens.len);
    for (0..want.tokens.len) |i| try testing.expectEqualStrings(want.slice(generated, i), got.slice(expanded, i));
    const changed = try cache.run(alloc, build_source, .{ .package = producer, .target = "x86_64-unknown-linux-gnu", .vars = &.{.{ .key = "CARGO_CFG_TARGET_OS", .value = "linux" }}, .files = &.{.{ .key = "input.txt", .value = "b" }} });
    try testing.expect(!changed.hit);
    try testing.expect(!std.meta.eql(env.key, changed.env.key));
    try testing.expectError(error.UnsupportedBuildScript, cache.run(alloc, "fn main() { unknown(); }", .{ .package = producer, .target = "x86_64-unknown-linux-gnu" }));
}

pub fn generatedItems() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.createDirPath(io, "producer/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "consumer"
        \\version = "1.0.0"
        \\[dependencies]
        \\producer = { path = "producer" }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data = "" });
    try tmp.dir.writeFile(io, .{ .sub_path = "producer/Cargo.toml", .data = "[package]\nname = \"producer\"\nversion = \"1.0.0\"\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "producer/build.rs", .data =
        \\use std::{env, fs, path::Path};
        \\fn main() {
        \\    println!("cargo:rustc-cfg=generated");
        \\    let out_dir = env::var("OUT_DIR").unwrap();
        \\    fs::write(Path::new(&out_dir).join("foo.rs"), "pub struct FromRam;").unwrap();
        \\}
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "producer/src/lib.rs", .data = "#[cfg(generated)]\n" ++ include_source });
    const path = try tmp.dir.realPathFileAlloc(io, "src/lib.rs", gpa);
    defer gpa.free(path);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    var cache: runner.Cache = .{};
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{
        .build_scripts = .{ .cache = &cache, .allocator = arena.allocator() },
    });
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    for (ws.files.items(.src)) |src| {
        if (std.mem.indexOf(u8, src, "FromRam") != null) break;
    } else return error.MissingGeneratedItem;
}

pub fn lookupTable() !void {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var cache: runner.Cache = .{};
    const source =
        \\fn square(i: usize) -> usize { i * i }
        \\fn main() {
        \\    let mut table = String::new();
        \\    table.push_str("pub const SQUARES: [usize; 6] = [");
        \\    for i in 0..6 {
        \\        table.push_str(&format!("{},", square(i)));
        \\    }
        \\    table.push_str("];");
        \\    let out = std::env::var("OUT_DIR").unwrap();
        \\    std::fs::write(std::path::Path::new(&out).join("table.rs"), table).unwrap();
        \\    println!("cargo:rustc-cfg=generated");
        \\    println!("cargo:rerun-if-changed=input.txt");
        \\}
    ;
    const first = try cache.run(a, source, .{ .files = &.{.{ .key = "input.txt", .value = "a" }} });
    try testing.expect(!first.hit);
    try testing.expectEqualStrings("pub const SQUARES: [usize; 6] = [0,1,4,9,16,25,];", first.env.files.get("table.rs") orelse return error.MissingOutput);
    try testing.expectEqual(2, first.env.stdout.items.len);
    try testing.expectEqualStrings("cargo:rustc-cfg=generated", first.env.stdout.items[0]);
    try testing.expectEqual(1, first.env.cfgs.items.len);
    try testing.expectEqualStrings("generated", first.env.cfgs.items[0]);
    const same = try cache.run(a, source, .{ .profile = "release", .files = &.{.{ .key = "input.txt", .value = "a" }} });
    try testing.expect(same.hit);
    const changed = try cache.run(a, source, .{ .files = &.{.{ .key = "input.txt", .value = "b" }} });
    try testing.expect(!changed.hit);
    try testing.expect(!std.meta.eql(first.env.key, changed.env.key));
}

pub fn loopArithmetic() !void {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var cache: runner.Cache = .{};
    const source =
        \\use std::fmt::Write;
        \\fn main() {
        \\    let mut table = String::new();
        \\    let mut i = 0;
        \\    while i < 4 {
        \\        write!(table, "{},", i * 2 + 1).unwrap();
        \\        i += 1;
        \\    }
        \\    let out = std::env::var("OUT_DIR").unwrap();
        \\    std::fs::write(std::path::Path::new(&out).join("odd.txt"), table).unwrap();
        \\}
    ;
    const result = try cache.run(arena.allocator(), source, .{});
    try testing.expectEqualStrings("1,3,5,7,", result.env.files.get("odd.txt") orelse return error.MissingOutput);
}
