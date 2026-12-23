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
    if (options.read.len > 1) return error.MultipleEvalRoots;
    if (options.read.len == 0) options.read = &.{"."};
    if (options.read[0].len == 0) return error.EmptyEvalRoot;
    options.restricted = true;
    return .{ .expr = expr, .options = options };
}

const File = struct { path: S, text: S };
const manifest =
    \\[package]
    \\name = "cell"
    \\version = "0.1.0"
    \\edition = "blaze-2026.11"
    \\[dependencies]
    \\blaze-rows = { path = "crates/blaze-rows" }
    \\bstd = { package = "blaze-std", path = "crates/blaze-std", default-features = false }
    \\
++ sources.rows_workspace;

// Keep the native world outside the expression's lexical scope. argv[1] is the
// same canonical path passed to the sandbox, never interpolated into source.
const prefix =
    \\use blaze_rows::prelude::*;
    \\fn main() -> Result<(), String> {
    \\    let root = std::env::args_os().nth(1).ok_or("missing eval root")?;
    \\    let io = bstd::Io::native(bstd::io::NativeWorld {
    \\        root: root.as_ref(), threads: 1, above: 0, seed: None,
    \\        env: bstd::env::Vars::given(Vec::new()),
    \\        args: bstd::args::ArgList::given(Vec::new()),
    \\        host_name: "".into(), limits: bstd::io::Limits::USUAL,
    \\    }).map_err(|e| e.to_string())?;
    \\    let context = io.cx(core::time::Duration::MAX, bstd::mem::TASK_FRAME).map_err(|e| e.to_string())?;
    \\    let root = io.need_fs().map_err(|e| e.to_string())?.root().read_only();
    \\    let out = io.need_out().map_err(|e| e.to_string())?;
    \\    evaluate(root, context, out).map_err(|e| e.to_string())
    \\}
    \\fn evaluate(root: bstd::fs::Dir<bstd::fs::ReadOnly>, context: bstd::Cx, out: bstd::out::Out) -> Result<(), blaze_rows::ShowError> {
    \\    with dir = root, cx = context, out = out {
    \\        Show::show({
    \\
;
const suffix = "\n        })\n    }\n}\n";
const wrapper_lines = blk: {
    @setEvalBranchQuota(10000);
    break :blk std.mem.count(u8, prefix, "\n");
};

fn generate(a: A, expr: S) ![]File {
    const files = try a.alloc(File, 2 + sources.rows.len);
    files[0] = .{ .path = "Cargo.toml", .text = manifest };
    files[1] = .{ .path = "src/main.rs", .text = try std.mem.concat(a, u8, &.{ prefix, expr, suffix }) };
    for (&sources.rows, files[2..]) |*row, *file| {
        file.* = .{ .path = row.name, .text = row.text };
    }
    return files;
}

fn key(a: A, files: []const File, version: S) ![32]u8 {
    const parts = try a.alloc(S, 1 + 2 * files.len);
    defer a.free(parts);
    parts[0] = version;
    for (files, 0..) |file, i| {
        parts[1 + 2 * i] = file.path;
        parts[2 + 2 * i] = file.text;
    }
    return @import("../store/bundle.zig").keyedDomainHash("blaze eval", parts);
}

fn prepare(a: A, io: Io, expr: S) !S {
    const files = try generate(a, expr);
    const dir = try std.fs.path.join(a, &.{ try commands.userHome(), ".blaze/eval", &std.fmt.bytesToHex(try key(a, files, sources.version), .lower) });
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
            const mapped = std.math.clamp(n -| wrapper_lines, 1, last);
            try w.print(" --> cell:{d}:", .{mapped});
            wrapper = n <= wrapper_lines or n - wrapper_lines > last;
            gutter = if (wrapper) null else mapped;
            if (n <= wrapper_lines) {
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
    const root = try Io.Dir.cwd().realPathFileAlloc(io, cell.options.read[0], a);
    const folder = try Io.Dir.cwd().openDir(io, root, .{});
    folder.close(io);
    cell.options.read = &.{root};
    cell.options.build.dir = try prepare(a, io, expr);
    var out = Io.Writer.Allocating.init(a);
    const result = commands.run(io, cell.options, &.{root}, &out.writer);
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
    try t.expectEqualStrings(".", plain.options.read[0]);
    try t.expect(plain.options.restricted and !plain.options.net and plain.options.write.len == 0);
    const cell = (try parse(a, &.{ "--grant", "fs=ro:x", "--grant", "net", "--grant", "fs=rw:y", "-" })).?;
    try t.expectEqualStrings("-", cell.expr);
    try t.expect(cell.options.net and cell.options.restricted);
    try t.expectEqualStrings("x", cell.options.read[0]);
    try t.expectEqualStrings("y", cell.options.write[0]);
    try t.expectError(error.EmptyEvalRoot, parse(a, &.{ "--grant", "fs=ro:", "ls_all()" }));
    try t.expectError(error.MultipleEvalRoots, parse(a, &.{ "--grant", "fs=ro:x", "--grant", "fs=ro:y", "ls_all()" }));
    for ([_][]const S{ &.{}, &.{"--grant"}, &.{ "--grant", "net" }, &.{ "1", "2" }, &.{ "--bin", "x", "1" }, &.{ "--grant", "all", "1" } }) |args|
        try t.expect(try parse(a, args) == null);
}

test "eval binds the read-only root and context around the unmodified cell" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const expr = "ls(\"src\").where(.size > 10k)\n.sort(-.size) // end";
    const files = try generate(arena.allocator(), expr);
    try t.expectEqualStrings("Cargo.toml", files[0].path);
    try t.expect(std.mem.indexOf(u8, files[0].text, "edition = \"blaze-2026.11\"\n[dependencies]\nblaze-rows = { path = \"crates/blaze-rows\" }") != null);
    try t.expect(std.mem.indexOf(u8, files[0].text, "path = \"crates/blaze-std\"") != null);
    try t.expectEqualStrings("src/main.rs", files[1].path);
    try t.expectEqualStrings(prefix ++ expr ++ suffix, files[1].text);
    try t.expectEqual(1, std.mem.count(u8, prefix, "Io::native("));
    try t.expect(std.mem.indexOf(u8, prefix, ".root().read_only()") != null);
    try t.expect(std.mem.indexOf(u8, prefix, "with dir = root, cx = context, out = out") != null);
    for ([_]S{ "crates/blaze-rows/Cargo.toml", "crates/blaze-rows/src/lib.rs", "crates/blaze-rows/src/code.rs", "crates/blaze-rows/src/query.rs", "crates/blaze-rows/src/files.rs", "crates/blaze-std/Cargo.toml", "crates/blaze-std/src/fs.rs" }) |path| {
        for (files[2..]) |file| {
            if (common.eq(path, file.path)) {
                if (common.eq(path, "crates/blaze-rows/Cargo.toml")) try t.expect(std.mem.indexOf(u8, file.text, "name = \"blaze-rows\"") != null);
                break;
            }
        } else return error.MissingEvalFile;
    }
    for (&sources.rows, files[2..]) |*row, file| {
        try t.expectEqualStrings(row.name, file.path);
        try t.expectEqualStrings(row.text, file.text);
    }
}

test "eval keys every generated file and the compiler version" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const files = try generate(a, "ls_all()");
    const id = try key(a, files, "a");
    try t.expectEqualSlices(u8, &id, &try key(a, try generate(a, "ls_all()"), "a"));
    try t.expect(!common.eq(&id, &try key(a, try generate(a, "2"), "a")));
    try t.expect(!common.eq(&id, &try key(a, files, "b")));
    // Mutate each input on a small cell, then check the whole bundle in one pass.
    const sample = try a.dupe(File, files[0..7]);
    const original = try key(a, sample, "a");
    for (sample) |*file| {
        const saved = file.*;
        file.text = "changed";
        try t.expect(!common.eq(&original, &try key(a, sample, "a")));
        file.* = saved;
        file.path = "elsewhere";
        try t.expect(!common.eq(&original, &try key(a, sample, "a")));
        file.* = saved;
    }
    const parts = try a.alloc(S, 1 + 2 * files.len);
    parts[0] = "a";
    var at: usize = 1;
    for (files) |file| {
        parts[at] = file.path;
        parts[at + 1] = file.text;
        at += 2;
    }
    try t.expectEqualSlices(u8, &id, &@import("../store/bundle.zig").keyedDomainHash("blaze eval", parts));
}

test "eval positions start at the expression and preserve dependency diagnostics" {
    var out = Io.Writer.Allocating.init(t.allocator);
    defer out.deinit();
    const input = try std.fmt.allocPrint(t.allocator, " --> src/main.rs:{d}:4\n  |\n{d} | 1 + x\n  |     ^\n --> src/main.rs:{d}:2\n --> src/main.rs:{d}:1\n  |\n{d} | }}) }}\n  | ^\n --> blaze-rows/src/lib.rs:7:3\n", .{ wrapper_lines + 1, wrapper_lines + 1, wrapper_lines + 2, wrapper_lines + 3, wrapper_lines + 3 });
    defer t.allocator.free(input);
    try diagnostics(&out.writer, input, "1 + x\n y");
    try t.expectEqualStrings(" --> cell:1:4\n  |\n1 | 1 + x\n  |     ^\n --> cell:2:2\n --> cell:2:3\n --> blaze-rows/src/lib.rs:7:3\n", out.written());
}
