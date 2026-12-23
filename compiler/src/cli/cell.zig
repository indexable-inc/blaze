//! One ordinary package per cell. Grants affect execution only.
const std = @import("std");
const sources = @import("sources");
const commands = @import("../project/commands.zig");
const common = @import("../fast/command.zig");
const publication = @import("../store/publication.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

const project = @import("repl_project.zig");
const session = @import("repl_session.zig");
const File = struct { path: S, text: S };
const channel_manifest = 3 + sources.rows.len;
const file_count = channel_manifest + 1 + sources.channel.len;
const Files = [file_count]File;
const prefix = "use blaze_rows::prelude::*; fn main() -> Result<(), blaze_rows::Error> { Show::show({\n";
const suffix = "\n}) }\n";
fn manifest(comptime name: S, comptime edition: S) S {
    return "[package]\nname = \"" ++ name ++ "\"\nversion = \"0.1.0\"\nedition = \"" ++ edition ++ "\"\n";
}

fn generate(a: A, expr: S) !Files {
    return package(a, expr, false);
}

fn package(a: A, expr: S, query: bool) !Files {
    const head = if (query) "use blaze_rows::prelude::*; fn main() -> Result<(), blaze_rows::Error> { let mut __blaze_answer_storage = [0u8; " ++ std.fmt.comptimePrint("{d}", .{project.capacity}) ++ "]; Show::show({\n" else prefix;
    var files: Files = undefined;
    files[0] = .{ .path = "Cargo.toml", .text = comptime manifest("cell", "blaze-2027") ++ "[dependencies]\nblaze-rows = { path = \"blaze-rows\" }\n" };
    files[1] = .{ .path = "src/main.rs", .text = try std.mem.concat(a, u8, &.{ head, expr, suffix }) };
    files[2] = .{ .path = "blaze-rows/Cargo.toml", .text = comptime manifest("blaze-rows", "2024") ++ "[dependencies]\nblaze-channel = { path = \"../blaze-channel\" }\n" };
    for (sources.rows, files[3..channel_manifest]) |row, *file| {
        file.* = .{ .path = try std.mem.concat(a, u8, &.{ "blaze-rows/src/", row.name }), .text = if (query and common.eq(row.name, "lib.rs")) try std.mem.concat(a, u8, &.{ row.text, "\npub mod project;\n" }) else row.text };
    }
    files[channel_manifest] = .{ .path = "blaze-channel/Cargo.toml", .text = comptime manifest("blaze-channel", "2024") };
    for (sources.channel, files[channel_manifest + 1 ..]) |source, *file| {
        file.* = .{ .path = try std.mem.concat(a, u8, &.{ "blaze-channel/src/", source.name }), .text = source.text };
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

fn prepare(a: A, io: Io, expr: S, query: bool) !S {
    const files = try package(a, expr, query);
    if (files[1].text.len > 64 << 20) return error.SessionTooLarge;
    const dir = try std.fs.path.join(a, &.{ try commands.userHome(), ".blaze/eval", &std.fmt.bytesToHex(key(&files, sources.version), .lower), "cell" });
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
// The first `earlier` lines of `expr` are declarations of the session, so a cell's own lines count from 1.
fn diagnostics(w: *Io.Writer, text: S, expr: S, earlier: usize) !void {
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
            const line_of_all = if (n <= 1) earlier + 1 else @min(n - 1, last);
            const mapped = if (line_of_all > earlier) line_of_all - earlier else line_of_all;
            try w.print(" --> {s}:{d}:", .{ if (line_of_all > earlier) "cell" else "session", mapped });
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

pub const limit = (64 << 20) - prefix.len - suffix.len;
/// Says why a cell was refused before the compiler read it.
pub fn refuse(w: *Io.Writer, err: anyerror) !void {
    if (session.advice(err)) |text| try w.print("blaze: {t}: {s}\n", .{ err, text }) else try w.print("blaze: {t}\n", .{err});
}

const Reads = struct { names: std.array_hash_map.String(void) = .empty, computed: bool = false };

/// The variables of the environment that `source` names in a call of `var` or `var_os`.
fn reads(a: A, source: S) !Reads {
    const lexer = @import("../rust/syntax/lexer.zig");
    var lexed = try lexer.lex(a, source);
    const tags = lexed.tokens.items(.tag);
    var found: Reads = .{};
    for (tags, 0..) |tag, i| {
        if (tag != .ident or i + 2 >= tags.len or tags[i + 1] != .l_paren) continue;
        const callee = lexed.slice(source, i);
        if (!common.eq(callee, "var") and !common.eq(callee, "var_os")) continue;
        const literal = tags[i + 2] == .str_lit or tags[i + 2] == .raw_str_lit;
        const name = if (literal) lexer.unescapeStringLit(a, lexed.slice(source, i + 2), tags[i + 2]) catch null else null;
        if (name) |n| try found.names.put(a, n, {}) else found.computed = true;
    }
    return found;
}

/// Names the grant for each variable that the program asks for and was not given. The program only learns that there is
/// no such variable, and may well go on without it, so this goes by the source. The declarations of the session count
/// only when the program failed, else each cell after one would say this.
fn hidden(a: A, w: *Io.Writer, text: S, before: S, given: []const S, failed: bool) !void {
    const own = try reads(a, text);
    const others: Reads = if (failed and own.names.count() == 0) try reads(a, before) else .{};
    const names = if (own.names.count() != 0) own.names.keys() else if (failed and (own.computed or others.computed) and others.names.count() == 0) &[_]S{"NAME"} else others.names.keys();
    next: for (names) |name| {
        for ([_][]const S{ given, @import("../project/confined.zig").temps }) |has| for (has) |n| if (common.eq(n, name)) continue :next;
        try w.print("blaze: a cell sees no variable of the environment that it was not given. Only the person can give it {s}, when they start blaze: --grant 'env={s}'\n", .{ name, name });
    }
}

test "eval names the grant for each variable that a cell asks for" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]struct { S, S, bool, []const S }{
        .{ "std::env::var(\"HOME\").is_ok()", "", false, &.{"HOME"} },
        .{ "(env::var_os(r\"A\"), var(\"B\"), var(\"GIVEN\"), var(\"TMPDIR\"))", "", true, if (@import("builtin").os.tag == .windows) &.{ "A", "B", "TMPDIR" } else &.{ "A", "B" } },
        .{ "home()", "fn home() -> String { std::env::var(\"HOME\").unwrap() }\n", true, &.{"HOME"} },
        .{ "home()", "fn home() -> String { std::env::var(\"HOME\").unwrap() }\n", false, &.{} },
        .{ "std::env::var(name()).unwrap()", "", true, &.{"NAME"} },
        .{ "std::env::var(name()).is_ok()", "", false, &.{} },
        .{ "\"HOME\".len() + variable(\"B\")", "", true, &.{} },
    }) |case| {
        var out = Io.Writer.Allocating.init(a);
        try hidden(a, &out.writer, case[0], case[1], &.{"GIVEN"}, case[2]);
        try t.expectEqual(case[3].len, std.mem.countScalar(u8, out.written(), '\n'));
        for (case[3]) |name| try t.expect(std.mem.find(u8, out.written(), try std.fmt.allocPrint(a, "--grant 'env={s}'", .{name})) != null);
    }
}

pub const Result = struct { status: u8, diagnostics_text: S, output: S = "", snapshot: ?S = null };
pub const Cell = struct {
    text: S,
    options: commands.RunOptions,
    snapshot: ?S = null,
    interactive: bool = false,
    stream_stdout: bool = false,
};

// Unlink before starting the guest. Neither another session nor a later run
// can read or change this output by path.
fn capture(a: A, io: Io, dir: S) !Io.File {
    var id: [16]u8 = undefined;
    io.random(&id);
    const path = try std.fs.path.join(a, &.{ dir, &std.fmt.bytesToHex(id, .lower) });
    const file = try Io.Dir.cwd().createFile(io, path, .{ .read = true, .exclusive = true, .permissions = if (@import("builtin").os.tag == .windows) .default_file else .fromMode(0o600) });
    errdefer file.close(io);
    try Io.Dir.cwd().deleteFile(io, path);
    return file;
}

fn readOutput(a: A, io: Io, file: Io.File) !S {
    const len = try file.length(io);
    if (len > 64 << 20) return error.CellOutputTooLarge;
    const data = try a.alloc(u8, @intCast(len));
    if (try file.readPositionalAll(io, data, 0) != len) return error.ShortCellOutput;
    return data;
}

pub fn evaluate(a: A, io: Io, cell: Cell) !Result {
    var run = cell.options;
    run.restricted = true;
    run.build.stays = true;
    if (cell.interactive) run.input = "";
    const text = std.mem.trim(u8, cell.text, " \r\n\t");
    if (text.len > limit) return error.CellTooLarge;
    var broken = false;
    const decl = if (cell.snapshot != null) session.declaration(a, text) catch |err| blk: {
        if (err != error.BrokenReplItem) return err;
        broken = true;
        break :blk text;
    } else null;
    const request = if (decl == null) try project.parse(a, text) else null;
    if (request) |req| {
        if (req.result == .write and run.write.len == 0) return .{
            .status = 2,
            .diagnostics_text = "project: .write() needs blaze eval --grant fs=rw:PATH for the directory containing the files\n",
        };
    }
    const body = if (request) |req| try req.expression(a) else decl orelse cell.text;
    const before = try session.restore(a, cell.snapshot orelse "");
    const expr = try std.mem.concat(a, u8, &.{ before, body });
    run.build.dir = try prepare(a, io, expr, request != null);
    var out = Io.Writer.Allocating.init(a);
    var rendered = Io.Writer.Allocating.init(a);
    var project_status: u8 = 0;
    if (request) |req| {
        try @import("../project/confined.zig").supported();
        // Check the query before authorizing a build or test.
        const checked = try commands.checkRows(io, run.build.dir, .kept, &out.writer, null, true);
        if (checked != 0) {
            try diagnostics(&rendered.writer, out.written(), expr, std.mem.countScalar(u8, before, '\n'));
            return .{ .status = checked, .diagnostics_text = rendered.written() };
        }
        var log = Io.Writer.Allocating.init(a);
        const answer = req.run(a, io, &log.writer) catch |err| {
            try rendered.writer.writeAll(log.written());
            try rendered.writer.print("project: {t}\n", .{err});
            return .{ .status = 2, .diagnostics_text = rendered.written() };
        };
        project_status = answer.status;
        // An incomplete row carries the error name. The log has the remedy.
        if (project_status == 2) try rendered.writer.writeAll(log.written());
        run.input = answer.input;
    }
    run.output = if (!cell.stream_stdout and decl == null and @import("builtin").os.tag != .windows) try capture(a, io, run.build.dir) else null;
    defer if (run.output) |file| file.close(io);
    const result = if (decl != null) commands.checkRows(io, run.build.dir, .kept, &out.writer, null, true) else commands.run(io, run, &.{}, &out.writer);
    try diagnostics(&rendered.writer, out.written(), expr, std.mem.countScalar(u8, before, '\n'));
    const refused = std.mem.find(u8, out.written(), "could not compile") != null or std.mem.find(u8, out.written(), "not checked") != null;
    if (decl == null and !refused) try hidden(a, &rendered.writer, text, before, run.env, if (result) |code| code != 0 else |_| false);
    const status = result catch |err| blk: {
        if (err != error.GapConfinedRunner and err != error.GapLandlock) return err;
        try rendered.writer.print("blaze eval cannot confine this program ({t})\n", .{err});
        break :blk @as(u8, 2);
    };
    // It was only checked, and nothing of it is kept.
    if (broken and status == 0) return error.BrokenReplItem;
    return .{
        .status = if (status != 0) status else project_status,
        .diagnostics_text = rendered.written(),
        .output = if (run.output) |file| try readOutput(a, io, file) else "",
        .snapshot = if (status == 0 and decl != null) try session.append(a, cell.snapshot.?, decl.?) else null,
    };
}

const t = std.testing;

test "eval generates a blaze-2027 package and the complete path dependency" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const files = try generate(arena.allocator(), "1 +\n2 // end");
    try t.expectEqualStrings("Cargo.toml", files[0].path);
    try t.expect(std.mem.indexOf(u8, files[0].text, "edition = \"blaze-2027\"\n[dependencies]\nblaze-rows = { path = \"blaze-rows\" }") != null);
    try t.expectEqualStrings("src/main.rs", files[1].path);
    try t.expectEqualStrings("use blaze_rows::prelude::*; fn main() -> Result<(), blaze_rows::Error> { Show::show({\n1 +\n2 // end\n}) }\n", files[1].text);
    try t.expectEqualStrings("blaze-rows/Cargo.toml", files[2].path);
    try t.expect(std.mem.indexOf(u8, files[2].text, "name = \"blaze-rows\"") != null);
    for (sources.rows, files[3..channel_manifest]) |row, file| {
        try t.expectEqualStrings(try std.mem.concat(arena.allocator(), u8, &.{ "blaze-rows/src/", row.name }), file.path);
        try t.expectEqualStrings(row.text, file.text);
    }
    try t.expect(std.mem.indexOf(u8, files[2].text, "../blaze-channel") != null);
    try t.expectEqualStrings("blaze-channel/Cargo.toml", files[channel_manifest].path);
    for (sources.channel, files[channel_manifest + 1 ..]) |source, file| {
        try t.expectEqualStrings(try std.mem.concat(arena.allocator(), u8, &.{ "blaze-channel/src/", source.name }), file.path);
        try t.expectEqualStrings(source.text, file.text);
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
    try diagnostics(&out.writer, " --> src/main.rs:2:4\n  |\n2 | 1 + x\n  |     ^\n --> src/main.rs:3:2\n --> src/main.rs:4:1\n  |\n4 | }) }\n  | ^\n --> blaze-rows/src/lib.rs:7:3\n", "1 + x\n y", 0);
    try t.expectEqualStrings(" --> cell:1:4\n  |\n1 | 1 + x\n  |     ^\n --> cell:2:2\n --> cell:2:3\n --> blaze-rows/src/lib.rs:7:3\n", out.written());
    out.clearRetainingCapacity();
    // Two lines of the session, then the cell. The wrapper's own first line counts as the cell's.
    try diagnostics(&out.writer, " --> src/main.rs:4:1\n  |\n4 | f(1)\n  | ^\n --> src/main.rs:3:4\n  |\n3 | fn f() {}\n --> src/main.rs:1:9\n --> src/main.rs:5:1\n", "let a = 1;\nfn f() {}\nf(1)", 2);
    try t.expectEqualStrings(" --> cell:1:1\n  |\n1 | f(1)\n  | ^\n --> session:2:4\n  |\n2 | fn f() {}\n --> cell:1:1\n --> cell:1:5\n", out.written());
}
