const std = @import("std");
const testing = std.testing;
const Io = std.Io;
const workspace = @import("../sema/workspace/mod.zig");
const aarch64 = @import("../codegen/aarch64.zig");

const windows = @import("builtin").os.tag == .windows;
const blaze_path = if (windows) "zig-out/bin/blaze.exe" else "zig-out/bin/blaze";

test "e2e 16: CLI UX — unknown target prints clean diagnostic + hint with zero Zig stack trace" {
    const manifest = @import("../front/manifest.zig");
    const gpa = testing.allocator;
    const io = testing.io;
    const src =
        \\[workspace]
        \\members = ["."]
        \\[package]
        \\name = "demo"
        \\version = "0.1.0"
        \\[[bin]]
        \\name = "runner"
        \\path = "main.rs"
    ;
    var parsed = try manifest.parse(gpa, src);
    defer parsed.deinit(gpa);
    try testing.expect(parsed.has_workspace);
    try testing.expectEqual(@as(usize, 1), parsed.workspace_members.items.len);
    try testing.expectEqualStrings(".", parsed.workspace_members.items[0]);
    try testing.expectEqual(@as(usize, 1), parsed.bins.items.len);
    try testing.expectEqualStrings("runner", parsed.bins.items[0].name);
    try testing.expectEqualStrings("main.rs", parsed.bins.items[0].path orelse return error.MissingBinPath);

    const exe = try Io.Dir.cwd().realPathFileAlloc(io, blaze_path, gpa);
    defer gpa.free(exe);
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = src });
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = "fn main() {}\n" });
    const run = try std.process.run(gpa, io, .{ .argv = &.{ exe, "run", "nonexistent_arg" }, .cwd = .{ .dir = tmp.dir } });
    defer gpa.free(run.stdout);
    defer gpa.free(run.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 1 }, run.term);
    try testing.expect(std.mem.indexOf(u8, run.stderr, "blaze: error: unknown target 'nonexistent_arg'") != null);
    try testing.expect(std.mem.indexOf(u8, run.stderr, "hint: to pass arguments to the binary, use: blaze run -- <args>") != null);
    try testing.expect(std.mem.indexOf(u8, run.stderr, ".zig:") == null);
}

test "e2e 16: live patches CLI environment and flags reach disk workers" {
    const io = testing.io;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const exe = try Io.Dir.cwd().realPathFileAlloc(io, blaze_path, a);
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "main.bl", .data =
        \\#[derive(Serialize, Deserialize)] struct Wire { value: u32 }
        \\#[derive(Error)] enum Fault { #[error("bad")] Bad }
        \\fn main() -> u64 { 42 }
    });
    var env = try testing.environ.createMap(a);
    const flag = "--disable-patch=serde_derive";
    const Case = struct { args: []const []const u8, env: []const u8 = "", exit: u8 = 0 };
    const program = if (windows) "program.exe" else "program";
    const output_path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(io, ".", a), program });
    const host = @import("builtin");
    const target = if (windows) "--target=x86_64-windows" else if (host.os.tag == .linux) "--target=x86_64-linux" else "--target=aarch64-macos";
    const cases = [_]Case{
        .{ .args = &.{ exe, "check", "main.bl" }, .exit = 2 },
        .{ .args = &.{ exe, "check", "main.bl", flag }, .exit = 2 },
        .{ .args = &.{ exe, "check", "main.bl" }, .env = "serde_derive", .exit = 2 },
        .{ .args = &.{ exe, "check", "main.bl", "--no-patches" } },
        .{ .args = &.{ exe, "check", "main.bl", flag }, .env = "thiserror-impl" },
        .{ .args = &.{ exe, "build", "main.bl", flag, target, "--release", "-o", program } },
    };
    var output: [cases.len][]const u8 = undefined;
    for (cases, 0..) |case, i| {
        try env.put("BLAZE_DISABLE_PATCHES", case.env);
        const run = try std.process.run(a, io, .{ .argv = case.args, .cwd = .{ .dir = tmp.dir }, .environ_map = &env });
        try testing.expectEqual(std.process.Child.Term{ .exited = case.exit }, run.term);
        output[i] = run.stdout;
    }
    try testing.expect(!std.mem.eql(u8, output[0], output[1]));
    try testing.expectEqualStrings(output[1], output[2]);
    try testing.expect(!std.mem.eql(u8, output[1], output[3]));
    try testing.expectEqualStrings(output[3], output[4]);

    // Linux arm64 has an ARM JIT but no native ELF writer yet.
    if (comptime host.cpu.arch == .x86_64 or host.os.tag == .macos) {
        const native = try std.process.run(a, io, .{ .argv = &.{output_path}, .cwd = .{ .dir = tmp.dir }, .environ_map = &env });
        try testing.expectEqual(std.process.Child.Term{ .exited = 42 }, native.term);
    }
    if (comptime @import("../codegen/jit.zig").arm_host) {
        const live = try std.process.run(a, io, .{ .argv = &.{ exe, "run", "main.bl", flag }, .cwd = .{ .dir = tmp.dir }, .environ_map = &env });
        try testing.expectEqual(std.process.Child.Term{ .exited = 42 }, live.term);
    }
}

test "e2e 16: both output streams share one redirected file, and every command explains itself" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest; // the redirection is a POSIX shell's
    const io = testing.io;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const exe = try Io.Dir.cwd().realPathFileAlloc(io, "zig-out/bin/blaze", a);
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "bad.rs", .data = "pub fn bad() -> u32 { \"x\" }\n" });
    const run = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ "/bin/sh", "-c", "echo first > log; \"$0\" check bad.rs >> log 2>&1; \"$0\" check bad.rs > both 2>&1", exe } });
    try testing.expectEqual(std.process.Child.Term{ .exited = 1 }, run.term);
    for ([_][]const u8{ "log", "both" }) |name| {
        const text = try tmp.dir.readFileAlloc(io, name, a, .unlimited);
        for ([_][]const u8{ "bad.rs:1:23: E0308", "1 errors)\n", "check failed for 'bad.rs'" }) |part|
            try testing.expect(std.mem.find(u8, text, part) != null);
    }
    for ([_][]const u8{ "check", "build", "run", "test", "climb", "store" }) |cmd| {
        const help = try std.process.run(a, io, .{ .argv = &.{ exe, cmd, "--help" } });
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, help.term);
        try testing.expect(std.mem.find(u8, help.stdout, cmd) != null);
    }
    const version = try std.process.run(a, io, .{ .argv = &.{ exe, "--version" } });
    try testing.expect(std.mem.startsWith(u8, version.stdout, "blaze "));
}

// The "e2e 16:" group depends on the installed CLI even in filtered builds.
test "e2e 16: build --dsym matches the live executable after a one-page code edit" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const io = testing.io;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const exe = try Io.Dir.cwd().realPathFileAlloc(io, blaze_path, a);
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dwarf = "program.dSYM/Contents/Resources/DWARF/program";
    for ([_]u8{ 41, 42 }) |expected| {
        const src = try std.fmt.allocPrint(a,
            \\#[inline(never)] fn answer() -> i32 {{ {d} }}
            \\fn main() -> i32 {{ answer() }}
        , .{expected});
        try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = src });
        const build = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ exe, "build", "main.rs", "--stats", "-o", "program" } });
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, build.term);
        try testing.expectError(error.FileNotFound, tmp.dir.access(io, "program.dSYM", .{}));
        // store/exec counts the refreshed UUID header in addition to the code page.
        if (expected == 42) try testing.expect(std.mem.find(u8, build.stdout, "delta_applied=true dirty_pages=2\n") != null);
    }
    const before = try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024));
    const commands = [_][]const []const u8{
        &.{ exe, "build", "main.rs", "--dsym", "-o", "program" },
        &.{"./program"},
        &.{ "/usr/bin/dwarfdump", "--verify", dwarf },
        &.{ "/usr/bin/dwarfdump", "--uuid", "program" },
        &.{ "/usr/bin/dwarfdump", "--uuid", dwarf },
    };
    var output: [commands.len][]const u8 = undefined;
    for (commands, 0..) |argv, i| {
        const run = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = argv });
        try testing.expectEqual(std.process.Child.Term{ .exited = if (i == 1) 42 else 0 }, run.term);
        output[i] = run.stdout;
    }
    try testing.expectEqualSlices(u8, before, try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024)));
    for (output[3..]) |line| try testing.expect(std.mem.startsWith(u8, line, "UUID: ") and line.len >= 42);
    try testing.expectEqualStrings(output[3][6..42], output[4][6..42]);

    // Take the PC from Apple's decoded rows, independently of Blaze's index.
    const lines = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ "/usr/bin/dwarfdump", "--debug-line", dwarf } });
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, lines.term);
    var rows = std.mem.tokenizeScalar(u8, lines.stdout, '\n');
    const pc = while (rows.next()) |row| {
        var fields = std.mem.tokenizeAny(u8, row, " \t");
        const address = fields.next() orelse continue;
        if (std.mem.startsWith(u8, address, "0x") and address.len == 18) break address;
    } else return error.MissingLineRow;
    const original = try tmp.dir.readFileAlloc(io, dwarf, a, .limited(1024 * 1024));
    try tmp.dir.deleteFile(io, dwarf);
    const lookup = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ exe, "debug-info", "program", "--pc", pc } });
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, lookup.term);
    try testing.expect(std.mem.find(u8, lookup.stdout, "main.rs") != null);
    const emit = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ exe, "debug-info", "program", "--emit-dsym" } });
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, emit.term);
    try testing.expectEqualSlices(u8, original, try tmp.dir.readFileAlloc(io, dwarf, a, .limited(1024 * 1024)));

    // Same image, new declaration lines. The latest debug build owns the index.
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = "\n#[inline(never)] fn answer() -> i32 { 42 }\nfn main() -> i32 { answer() }" });
    const moved = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ exe, "build", "main.rs", "--debug-info", "-o", "program" } });
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, moved.term);
    try testing.expectEqualSlices(u8, before, try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024)));
    const updated = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ exe, "debug-info", "program", "--pc", pc } });
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, updated.term);
    try testing.expect(!std.mem.eql(u8, updated.stdout, lookup.stdout));
}

test "e2e 16: build accepts GNU target triples and emits ELF and PE" {
    const io = testing.io;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const exe = try Io.Dir.cwd().realPathFileAlloc(io, blaze_path, a);
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = "fn main() -> i32 { 42 }" });
    inline for (.{ "linux", "windows" }, .{ "\x7fELF", "MZ" }) |os, magic| {
        const run = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ exe, "build", "main.rs", "--target=x86_64-" ++ os ++ "-gnu", "-o", os } });
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, run.term);
        const bytes = try tmp.dir.readFileAlloc(io, os, a, .limited(1024 * 1024));
        try testing.expect(std.mem.startsWith(u8, bytes, magic));
    }
}

test "e2e 16: verify --shallow returns updated values and rejects deep operations" {
    const io = testing.io;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const exe = try Io.Dir.cwd().realPathFileAlloc(io, blaze_path, a);
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const model =
        \\(def set (sig ((x i64)(v i64)) (tuple (x' i64)))
        \\ (spec)
        \\ (body (let* ( ($2 v)) (tuple $2))))
        \\(thm set.correct (satisfies set (spec set)))
        \\
    ;
    for ([_]struct { source: []const u8, exit: u8 }{
        .{ .source = "fn set(x: &mut i64, v: i64) { *x = v; }", .exit = 0 },
        .{ .source = "fn set(x: &mut i64, v: i64) { unsafe { *x = v; } }", .exit = 1 },
        .{ .source = "fn set(x: *mut i64, v: i64) { *x = v; }", .exit = 1 },
    }) |case| {
        try tmp.dir.writeFile(io, .{ .sub_path = "set.rs", .data = case.source });
        const run = try std.process.run(a, io, .{
            .argv = &.{ exe, "verify", "--shallow", "set.rs" },
            .cwd = .{ .dir = tmp.dir },
        });
        try testing.expectEqual(std.process.Child.Term{ .exited = case.exit }, run.term);
        try testing.expectEqualStrings(if (case.exit == 0) model else "", run.stdout);
        if (case.exit != 0) try testing.expect(run.stderr.len > 0);
    }
}
