//! One ordinary package per cell. Grants affect execution only.
const std = @import("std");
const sources = @import("sources");
const commands = @import("../project/commands.zig");
const common = @import("../fast/command.zig");
const publication = @import("../store/publication.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

pub const usage = "blaze eval [--grant net | fs=ro:PATH | fs=rw:PATH] EXPR  (- reads stdin)";
const Options = struct { expr: S, options: commands.RunOptions };

fn parse(a: A, args: []const S) !?Options {
    if (args.len % 2 == 0) return null;
    const expr = args[args.len - 1];
    if (std.mem.startsWith(u8, expr, "--")) return null;
    const flags = args[0 .. args.len - 1];
    var i: usize = 0;
    while (i < flags.len) : (i += 2) {
        if (!common.eq(flags[i], "--grant")) return null;
    }
    var options = try commands.RunOptions.parse(a, flags) orelse return null;
    options.restricted = true;
    return .{ .expr = expr, .options = options };
}

const File = struct { path: S, text: S };
const file_count = 3 + sources.rows.len;
const Files = [file_count]File;
const prefix = "use blaze_rows::prelude::*; fn main() -> Result<(), blaze_rows::Error> { Show::show({\n";
const suffix = "\n}) }\n";
fn manifest(comptime name: S) S {
    return "[package]\nname = \"" ++ name ++ "\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
}

fn generate(a: A, expr: S) !Files {
    var files: Files = undefined;
    files[0] = .{ .path = "Cargo.toml", .text = comptime manifest("cell") ++ "[dependencies]\nblaze-rows = { path = \"blaze-rows\" }\n" };
    files[1] = .{ .path = "src/main.rs", .text = try std.mem.concat(a, u8, &.{ prefix, expr, suffix }) };
    files[2] = .{ .path = "blaze-rows/Cargo.toml", .text = comptime manifest("blaze-rows") };
    for (sources.rows, files[3..]) |row, *file| {
        file.* = .{ .path = try std.mem.concat(a, u8, &.{ "blaze-rows/src/", row.name }), .text = row.text };
    }
    return files;
}

fn key(files: *const Files, version: S) [32]u8 {
    var parts: [1 + 2 * file_count]S = undefined;
    parts[0] = version;
    for (files, 0..) |file, i| {
        parts[1 + 2 * i] = file.path;
        parts[2 + 2 * i] = file.text;
    }
    return @import("../store/bundle.zig").keyedDomainHash("blaze eval", &parts);
}

fn prepare(a: A, io: Io, expr: S) !S {
    const files = try generate(a, expr);
    const dir = try std.fs.path.join(a, &.{ try commands.userHome(), ".blaze/eval", &std.fmt.bytesToHex(key(&files, sources.version), .lower) });
    for (files) |file| {
        const path = try std.fs.path.join(a, &.{ dir, file.path });
        // Preserve the build's input stamps on a hit.
        const old = Io.Dir.cwd().readFileAlloc(io, path, a, .limited(file.text.len + 1)) catch |err| if (err == error.FileNotFound) null else return err;
        if (old) |bytes| if (common.eq(bytes, file.text)) continue;
        try publication.write(io, .cwd(), path, &.{file.text}, .{ .make_path = true, .kind = .private });
    }
    return dir;
}

// report.write shows files relative to the package. Leave dependency frames alone.
fn diagnostics(w: *Io.Writer, text: S, expr: S) !void {
    if (text.len == 0) return;
    const last = 1 + std.mem.count(u8, expr, "\n");
    var lines = std.mem.splitScalar(u8, text, '\n');
    var first = true;
    var gutter: ?usize = null;
    var wrapper = false;
    while (lines.next()) |line| {
        if (wrapper and std.mem.indexOf(u8, line, " |") != null) continue;
        wrapper = false;
        if (!first) try w.writeByte('\n');
        first = false;
        if (std.mem.cutPrefix(u8, std.mem.trimStart(u8, line, " "), "--> src/main.rs:")) |where| {
            const colon = std.mem.indexOfScalar(u8, where, ':') orelse return error.InvalidCellPosition;
            const n = try std.fmt.parseInt(usize, where[0..colon], 10);
            const mapped = std.math.clamp(n -| 1, 1, last);
            try w.print(" --> cell:{d}:", .{mapped});
            wrapper = n <= 1 or n - 1 > last;
            gutter = if (wrapper) null else mapped;
            if (n <= 1) {
                try w.writeByte('1');
            } else if (wrapper) {
                const start = if (std.mem.lastIndexOfScalar(u8, expr, '\n')) |at| at + 1 else 0;
                var column: usize = 1;
                for (expr[start..]) |byte| column += @intFromBool(byte & 0xc0 != 0x80);
                try w.print("{d}", .{column});
            } else try w.writeAll(where[colon + 1 ..]);
            continue;
        }
        if (gutter) |number| {
            if (std.mem.indexOf(u8, line, " | ")) |bar| {
                if (bar != 0 and std.ascii.isDigit(line[0])) {
                    try w.print("{d}{s}", .{ number, line[bar..] });
                    gutter = null;
                    continue;
                }
            }
            if (!common.eq(std.mem.trimStart(u8, line, " "), "|")) gutter = null;
        }
        try w.writeAll(line);
    }
}

pub fn run(a: A, io: Io, args: []const S, stderr: *Io.Writer) !u8 {
    var cell = try parse(a, args) orelse return common.diagnose("usage: " ++ usage, .{});
    var buffer: [4096]u8 = undefined;
    var stdin = Io.File.stdin().readerStreaming(io, &buffer);
    const expr = if (common.eq(cell.expr, "-")) try stdin.interface.allocRemaining(a, .limited((64 << 20) - prefix.len - suffix.len)) else cell.expr;
    cell.options.build.dir = try prepare(a, io, expr);
    var out = Io.Writer.Allocating.init(a);
    const result = commands.run(io, cell.options, &.{}, &out.writer);
    try diagnostics(stderr, out.written(), expr);
    return result catch |err| {
        if (err != error.GapConfinedRunner and err != error.GapLandlock) return err;
        try stderr.print("blaze eval cannot confine this program ({t})\n", .{err});
        return 2;
    };
}

const t = std.testing;

test "eval accepts only grants followed by one expression" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const plain = (try parse(a, &.{"-1"})).?;
    try t.expectEqualStrings("-1", plain.expr);
    try t.expect(plain.options.restricted and !plain.options.net and plain.options.write.len == 0);
    const cell = (try parse(a, &.{ "--grant", "fs=ro:x", "--grant", "net", "--grant", "fs=rw:y", "-" })).?;
    try t.expectEqualStrings("-", cell.expr);
    try t.expect(cell.options.net and cell.options.restricted);
    try t.expectEqualStrings("x", cell.options.read[0]);
    try t.expectEqualStrings("y", cell.options.write[0]);
    for ([_][]const S{ &.{}, &.{"--grant"}, &.{ "--grant", "net" }, &.{ "1", "2" }, &.{ "--bin", "x", "1" }, &.{ "--grant", "all", "1" } }) |args|
        try t.expect(try parse(a, args) == null);
}

test "eval generates a 2024 package and the complete path dependency" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const files = try generate(arena.allocator(), "1 +\n2 // end");
    try t.expectEqualStrings("Cargo.toml", files[0].path);
    try t.expect(std.mem.indexOf(u8, files[0].text, "edition = \"2024\"\n[dependencies]\nblaze-rows = { path = \"blaze-rows\" }") != null);
    try t.expectEqualStrings("src/main.rs", files[1].path);
    try t.expectEqualStrings("use blaze_rows::prelude::*; fn main() -> Result<(), blaze_rows::Error> { Show::show({\n1 +\n2 // end\n}) }\n", files[1].text);
    try t.expectEqualStrings("blaze-rows/Cargo.toml", files[2].path);
    try t.expect(std.mem.indexOf(u8, files[2].text, "name = \"blaze-rows\"") != null);
    for ([_]S{ "blaze-rows/src/lib.rs", "blaze-rows/src/code.rs", "blaze-rows/src/query.rs", "blaze-rows/src/files.rs" }, files[3..], sources.rows) |path, file, row| {
        try t.expectEqualStrings(path, file.path);
        try t.expectEqualStrings(row.text, file.text);
    }
}

test "eval keys every generated file and the compiler version" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const files = try generate(a, "1");
    const id = key(&files, "a");
    try t.expectEqualSlices(u8, &id, &key(&try generate(a, "1"), "a"));
    try t.expect(!common.eq(&id, &key(&try generate(a, "2"), "a")));
    try t.expect(!common.eq(&id, &key(&files, "b")));
    for (0..files.len) |i| {
        var other = files;
        other[i].text = "changed";
        try t.expect(!common.eq(&id, &key(&other, "a")));
    }
}

test "eval positions start at the expression and preserve dependency diagnostics" {
    var out = Io.Writer.Allocating.init(t.allocator);
    defer out.deinit();
    try diagnostics(&out.writer, " --> src/main.rs:2:4\n  |\n2 | 1 + x\n  |     ^\n --> src/main.rs:3:2\n --> src/main.rs:4:1\n  |\n4 | }) }\n  | ^\n --> blaze-rows/src/lib.rs:7:3\n", "1 + x\n y");
    try t.expectEqualStrings(" --> cell:1:4\n  |\n1 | 1 + x\n  |     ^\n --> cell:2:2\n --> cell:2:3\n --> blaze-rows/src/lib.rs:7:3\n", out.written());
}
