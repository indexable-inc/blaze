//! One ordinary package per cell. Grants affect execution only.
const std = @import("std");
const sources = @import("sources");
const commands = @import("../project/commands.zig");
const common = @import("../fast/command.zig");
const publication = @import("../store/publication.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

const behavior = @import("behavior.zig");
const Rows = @import("../project/rows.zig").Rows;
const project = @import("repl_project.zig");
const session = @import("repl_session.zig");
const File = struct { path: S, text: S };
const channel_manifest = 3 + sources.rows.len;
const file_count = channel_manifest + 1 + sources.channel.len;
const Files = [file_count]File;
const prefix = "use blaze_rows::prelude::*; fn main() -> Result<(), blaze_rows::Error> { Show::show({\n";
const query_prefix = "use blaze_rows::prelude::*; fn main() -> Result<(), blaze_rows::Error> { let mut __blaze_answer_storage = [0u8; " ++ std.fmt.comptimePrint("{d}", .{project.capacity}) ++ "]; Show::show({\n";
const suffix = "\n}) }\n";
fn manifest(comptime name: S, comptime edition: S) S {
    return "[package]\nname = \"" ++ name ++ "\"\nversion = \"0.1.0\"\nedition = \"" ++ edition ++ "\"\n";
}

fn generate(a: A, expr: S) !Files {
    return package(a, expr, false);
}

fn package(a: A, expr: S, query: bool) !Files {
    const head = if (query) query_prefix else prefix;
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
pub const Result = struct { did: []const behavior.Did = &.{}, status: u8, diagnostics_text: S, output: S = "", snapshot: ?S = null };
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

pub const Runtime = @import("live_runtime.zig").Runtime;
const Active = @import("live_runtime.zig").Active;

pub const Cell = struct {
    runtime: ?*Runtime = null,
    seconds: u32 = 60,
    behaviors: []const S = &.{},
    eval_flags: []const S = &.{},
    json: bool = false,
    stream_writer: ?*Io.Writer = null,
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

pub fn forget(a: A, snapshot: S) !S {
    var record = try behavior.Record.load(a, snapshot);
    if (record.pending.len == 0) return snapshot;
    record.pending = &.{};
    return record.save(a);
}

pub fn evaluate(a: A, io: Io, cell: Cell) !Result {
    var record = try behavior.Record.load(a, cell.snapshot orelse "");
    const text = std.mem.trim(u8, cell.text, " \r\n\t");
    if (text.len > limit) return error.CellTooLarge;
    const accepted = record.take(text);
    for (cell.behaviors) |spec| if (!record.set(spec)) return error.InvalidBehavior;
    const input = accepted orelse behavior.Choice{ .text = text, .did = &.{} };
    var active: ?*Active = null;
    var announce = false;
    if (cell.runtime) |runtime| {
        if (record.declarations.len != 0 or record.replay) runtime.replay = true;
        active = runtime.open(io, cell.options) catch |err| blk: {
            if (err != error.LiveUnavailable) return err;
            runtime.replay = true;
            break :blk null;
        };
        announce = active == null and !record.replay;
        record.replay = active == null;
    }
    defer if (active) |live| live.abandon();
    var result = respond(Native{ .active = active }, a, io, cell, &record, input) catch |err| blk: {
        if (err == error.InvalidBehavior) break :blk Result{ .status = 2, .diagnostics_text = behavior.usage ++ "\n" };
        if (!announce) return err;
        var log: Io.Writer.Allocating = .init(a);
        try refuse(&log.writer, err);
        break :blk Result{ .status = 2, .diagnostics_text = log.written() };
    };
    if (announce) result.diagnostics_text = try std.mem.concat(a, u8, &.{ "Live session unavailable. Replaying items and literal bindings only.\n", result.diagnostics_text });
    if (cell.snapshot != null and result.snapshot == null) result.snapshot = try record.save(a);
    return result;
}

// A top-level string prints its contents, including newlines. Nested
// strings keep their Debug escaping so the enclosing value stays legible.
fn display(a: A, shown: S) !S {
    const literal = std.mem.cutSuffix(u8, shown, "\n") orelse return shown;
    if (literal.len < 2 or literal[0] != '"' or literal[literal.len - 1] != '"') return shown;
    const value = @import("../rust/syntax/lexer.zig").unescapeStringLit(a, literal, .str_lit) catch |err| {
        if (err == error.OutOfMemory) return err;
        return shown;
    };
    return std.mem.concat(a, u8, &.{ value, "\n" });
}

const Native = struct {
    active: ?*Active = null,
    fn check(self: Native, a: A, io: Io, options: *commands.RunOptions, expr: S, query: bool, w: *Io.Writer, rows: *Rows) !u8 {
        if (self.active) |live| return live.check(expr, w, rows);
        options.build.dir = try prepare(a, io, expr, query);
        return commands.checkRows(io, options.build.dir, .kept, w, rows, true);
    }
    fn run(self: Native, a: A, io: Io, cell: Cell, options: commands.RunOptions, expr: S, project_status: u8, start: usize) !Result {
        if (self.active) |live| {
            const reply = try live.run(cell.seconds);
            const failed = reply.status != .ok;
            var log: Io.Writer.Allocating = .init(a);
            if (failed) {
                const why: S = switch (reply.status) {
                    .cpu => try std.fmt.allocPrint(a, "time limit reached, stopped after {d} s. Set --limit SECONDS to change it", .{cell.seconds}),
                    .output_limit => "output exceeds the 64 MiB limit",
                    .panic_cell => "panic or early return",
                    .memory => "memory limit reached",
                    .prepared, .cancelled, .ok, .crash, .empty, .module, .slots, .threads, .system, .broken_frame => @tagName(reply.status),
                };
                try log.writer.print("Cell stopped ({s}). Session unchanged. External effects may remain.\n", .{why});
            }
            try hidden(a, &log.writer, expr, if (failed) try live.compiler.previous(a) else "", options.env, failed);
            const shown = try display(a, reply.shown);
            const output = try std.mem.concat(a, u8, &.{ reply.output, shown });
            return .{ .status = if (failed) 1 else project_status, .output = output, .diagnostics_text = log.written() };
        }
        return execute(a, io, cell, options, expr, project_status, start);
    }
};

fn respond(driver: anytype, a: A, io: Io, cell: Cell, record: *behavior.Record, input: behavior.Choice) !Result {
    const text = input.text;
    if (try record.show(a, text)) |line| return .{ .status = 0, .output = line, .diagnostics_text = "" };
    const active = if (@TypeOf(driver) == Native) driver.active else @as(?*Active, null);
    if (active) |live| {
        if (common.eq(text, "undo()")) {
            if (!try live.undo()) return .{ .status = 1, .diagnostics_text = "No earlier cell to restore.\n" };
            return .{ .status = 0, .diagnostics_text = "" };
        }
    }
    var run = cell.options;
    run.restricted = true;
    run.build.stays = true;
    if (cell.interactive) run.input = "";
    const decl = if (active == null and cell.snapshot != null) session.declaration(a, text) catch |err| blk: {
        if (err != error.BrokenReplItem) return err;
        break :blk text;
    } else null;
    const request = if (decl == null) try project.parse(a, text) else null;
    if (request) |req| {
        if (req.result == .write and run.write.len == 0) return .{ .status = 2, .diagnostics_text = "project: .write() needs blaze eval --grant fs=rw:PATH for the directory containing the files\n" };
        try @import("../project/confined.zig").supported();
    }
    const answer_path = if (active != null and request != null) try std.fs.path.join(a, &.{ active.?.compiler.dir, "answer" }) else null;
    const before = try session.restore(a, record.declarations);
    const earlier = std.mem.countScalar(u8, before, 10);
    const body = decl orelse text;
    var plan = behavior.Plan.init(a, body, if (active != null) 0 else prefix.len + before.len);
    try plan.did.appendSlice(a, input.did);
    var expr: S = undefined;
    var rendered = Io.Writer.Allocating.init(a);
    var remaining: usize = 16;
    var rounds: usize = 0;
    while (true) {
        // Only the query chain is written verbatim in the generated program.
        // A fix must never change which project operation was authorized.
        const generated = if (request) |req| blk: {
            var query = req;
            if (req.result == .rows) {
                plan.skip = text.len - req.chain.len;
                query.chain = plan.body[plan.skip..];
            } else plan.skip = plan.body.len;
            const value = if (answer_path) |path| try query.liveExpression(a, path) else try query.expression(a);
            plan.start = if (answer_path != null) value.len - project.Request.live_suffix.len else query_prefix.len + before.len + value.len;
            if (req.result == .rows) plan.start -= query.chain.len + "\n.run()?".len;
            break :blk value;
        } else plan.body;
        expr = try std.mem.concat(a, u8, &.{ before, generated });
        // Reserve one check for the batch. Only the original cell is free.
        var rows: Rows = .{ .a = a, .cell = .{ .enabled = record.enabled(), .start = plan.start, .end = plan.start + (plan.body.len - plan.skip), .limit = if (rounds == 4) 0 else remaining -| 1 } };
        var log = Io.Writer.Allocating.init(a);
        const status = try driver.check(a, io, &run, expr, request != null, &log.writer, &rows);
        if (status == 0) break;
        if (rounds == 0) {
            const bytes = log.written();
            const end = std.mem.indexOf(u8, bytes, "\nerror") orelse bytes.len;
            try diagnostics(&rendered.writer, bytes[0..end], expr, earlier);
            if (!std.mem.endsWith(u8, rendered.written(), "\n")) try rendered.writer.writeByte('\n');
        }
        remaining -= rows.tried;
        if (rounds == 4 or remaining == 0 or !try plan.advance(record, rows.items.items, if (cell.snapshot == null) cell.eval_flags else null)) {
            try rendered.writer.writeAll(plan.tried.written());
            return .{ .status = status, .diagnostics_text = rendered.written() };
        }
        rounds += 1;
        remaining -= 1;
    }
    var project_log: S = "";
    var answer = Io.Writer.Allocating.init(a);
    if (plan.did.items.len != 0 and !cell.json and record.say()) {
        for (plan.did.items, 0..) |did, i| {
            try answer.writer.writeAll(if (i == 0) "did: " else "; ");
            try answer.writer.writeAll(did.edit);
        }
        try answer.writer.writeByte('\n');
        if (cell.stream_writer) |stream| {
            try stream.writeAll(answer.written());
            try stream.flush();
            answer = .init(a);
        }
    }
    if (decl != null) {
        _ = try session.declaration(a, plan.body) orelse return error.InvalidSession;
        record.declarations = try session.append(a, record.declarations, plan.body);
    }
    if (plan.did.items.len != 0) record.repaired = try std.mem.concat(a, behavior.Choice, &.{ record.repaired, &.{.{ .text = plan.body, .did = plan.did.items }} });
    if (decl != null) return .{ .status = 0, .output = answer.written(), .diagnostics_text = "", .did = plan.did.items };
    // Enforce the record size limit before a guest can have effects.
    const snapshot = if (cell.snapshot != null) try record.save(a) else null;
    var project_status: u8 = 0;
    if (request) |req| {
        var log = Io.Writer.Allocating.init(a);
        const result = req.run(a, io, &log.writer) catch |err| {
            try rendered.writer.writeAll(log.written());
            try rendered.writer.print("project: {t}\n", .{err});
            return .{ .status = 2, .diagnostics_text = rendered.written() };
        };
        project_status = result.status;
        // An incomplete row carries the error name. The log has the remedy.
        if (project_status == 2) project_log = log.written();
        run.input = result.input;
    }
    if (answer_path) |path| try publication.write(io, .cwd(), path, &.{run.input.?}, .{ .kind = .private });
    defer if (answer_path) |path| Io.Dir.cwd().deleteFile(io, path) catch |err| std.debug.print("could not remove project answer ({t})\n", .{err});
    var result = try driver.run(a, io, cell, run, expr, project_status, before.len);
    if (project_log.len != 0) result.diagnostics_text = try std.mem.concat(a, u8, &.{ project_log, result.diagnostics_text });
    if (answer.written().len != 0) result.output = try std.mem.concat(a, u8, &.{ answer.written(), result.output });
    result.snapshot = snapshot;
    result.did = plan.did.items;
    return result;
}

fn execute(a: A, io: Io, cell: Cell, options: commands.RunOptions, expr: S, project_status: u8, start: usize) !Result {
    var out = Io.Writer.Allocating.init(a);
    var rendered = Io.Writer.Allocating.init(a);
    var run = options;
    const captured = if (!cell.stream_stdout and @import("builtin").os.tag != .windows) try capture(a, io, run.build.dir) else null;
    run.output = captured orelse options.output;
    defer if (captured) |file| file.close(io);
    const result = commands.run(io, run, &.{}, &out.writer);
    try diagnostics(&rendered.writer, out.written(), expr, std.mem.countScalar(u8, expr[0..start], '\n'));
    const refused = std.mem.find(u8, out.written(), "could not compile") != null or std.mem.find(u8, out.written(), "not checked") != null;
    if (!refused) try hidden(a, &rendered.writer, expr[start..], expr[0..start], run.env, if (result) |code| code != 0 else |_| false);
    const status = result catch |err| blk: {
        if (err != error.GapConfinedRunner and err != error.GapLandlock) return err;
        try rendered.writer.print("blaze eval cannot confine this program ({t})\n", .{err});
        break :blk @as(u8, 2);
    };
    return .{
        .status = if (status != 0) status else project_status,
        .diagnostics_text = rendered.written(),
        .output = if (captured) |file| try readOutput(a, io, file) else "",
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

test "eval tries two imports together, never runs trials and keeps the original error" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Use the real diagnostic and trial paths with a self-contained crate.
    const Driver = struct {
        executions: usize = 0,
        searches: usize = 0,
        checks: usize = 0,
        fn read(_: A, _: S) anyerror!S {
            return error.FileNotFound;
        }
        fn check(self: *@This(), alloc: A, _: Io, _: *commands.RunOptions, expr: S, _: bool, w: *Io.Writer, rows: *Rows) !u8 {
            self.checks += 1;
            var front: @import("../rust/session.zig").Session = try .init(alloc, &.{});
            const padding: [prefix.len]u8 = @splat(' ');
            const c = try front.add(.{ .symbols = front.symbols, .name = "cell", .file = "src/main.rs", .source = try std.mem.concat(alloc, u8, &.{ &padding, expr }), .id = @fromBackingInt(0), .read = read, .edition = .rust2021 });
            var db = try front.queries(1);
            const report = try @import("../rust/check.zig").program(alloc, t.allocator, &db, &.{.{ .crate = c }}, .{}, null, .flow, null);
            try @import("../project/report.zig").diagnose(alloc, w, ".", "cell", report, rows, &db);
            self.searches += rows.tried;
            return report.status();
        }
        fn run(self: *@This(), _: A, _: Io, _: Cell, _: commands.RunOptions, expr: S, _: u8, _: usize) !Result {
            self.executions += 1;
            try t.expect(std.mem.indexOf(u8, expr, "unwrap") == null);
            return .{ .status = 0, .diagnostics_text = "", .output = "42\n" };
        }
        fn submit(self: *@This(), alloc: A, record: *behavior.Record, text: S) !Result {
            return respond(self, alloc, t.io, .{ .options = .{ .build = .{} }, .text = text }, record, .{ .text = text, .did = &.{} });
        }
    };
    var driver: Driver = .{};
    var state: behavior.Record = .{};
    const good = try driver.submit(a, &state, "fn main() {}");
    try t.expectEqual(0, good.did.len);
    try t.expectEqual(0, driver.searches);
    try t.expectEqual(1, driver.executions);
    const lib = "mod m { pub fn x() -> bool {true} pub fn y() -> bool {false} } ";
    const result = try driver.submit(a, &state, lib ++ "fn f() -> bool { x() && y() }");
    try t.expectEqual(2, result.did.len);
    try t.expectEqual(2, driver.executions);
    try t.expectEqual(3, driver.checks);
    try t.expect(std.mem.startsWith(u8, result.output, "did: ") and std.mem.endsWith(u8, result.output, "\n42\n"));
    try t.expect(std.mem.indexOf(u8, state.repaired[0].text, "crate::m::x") != null);
    const failed = try driver.submit(a, &state, lib ++ "fn f() -> u8 { x() }");
    try t.expect(failed.status != 0);
    try t.expect(std.mem.indexOf(u8, failed.diagnostics_text, "tried: use crate::m::x  then") != null);
    try t.expectEqual(2, driver.executions);
    const choice = try driver.submit(a, &state, lib ++ "mod n {pub fn x() -> u8 {1}} fn f() -> bool { x() }");
    try t.expect(std.mem.indexOf(u8, choice.diagnostics_text, "blaze eval '") != null);
    try t.expect(std.mem.indexOf(u8, choice.diagnostics_text, "b  use crate::n::x  then") != null);
    try t.expectEqual(2, driver.executions);
}

test "cell checks stop at four rounds or sixteen trials even if more edits appear" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Repeated = struct {
        checks: usize = 0,
        trials: usize = 0,
        width: usize,
        fn check(self: *@This(), alloc: A, _: Io, _: *commands.RunOptions, expr: S, _: bool, w: *Io.Writer, rows: *Rows) !u8 {
            self.checks += 1;
            try w.writeAll(if (self.checks == 1) "error: original\n" else "error: later\n");
            const source = try std.mem.concat(alloc, u8, &.{ prefix, expr, suffix });
            for (0..self.width) |_| {
                if (!try rows.reserveTrial("src/main.rs")) break;
                self.trials += 1;
                try rows.add(.{ .fixes = &.{.{
                    .producer = .wrap,
                    .kind = .sure,
                    .outcome = .then,
                    .first = "later",
                    .name = "Some(..)",
                    .edits = &.{.{ .file = "src/main.rs", .original = source, .start = prefix.len, .end = prefix.len + expr.len, .text = try std.mem.concat(alloc, u8, &.{ "Some(", expr, ")" }) }},
                }} });
            }
            return 1;
        }
        fn run(_: *@This(), _: A, _: Io, _: Cell, _: commands.RunOptions, _: S, _: u8, _: usize) !Result {
            return error.TestUnexpectedResult;
        }
    };
    for ([_]usize{ 1, 20 }, [_]usize{ 5, 2 }) |width, checks| {
        var driver: Repeated = .{ .width = width };
        var record: behavior.Record = .{};
        const result = try respond(&driver, a, t.io, .{ .text = "x", .options = .{ .build = .{} } }, &record, .{ .text = "x", .did = &.{} });
        try t.expectEqual(1, result.status);
        try t.expectEqual(checks, driver.checks);
        if (width == 20) try t.expectEqual(16, driver.trials + driver.checks - 1);
        try t.expect(std.mem.startsWith(u8, result.diagnostics_text, "error: original\ntried:"));
        try t.expectEqual(0, result.did.len);
    }
}

test "replay announces itself once across processes and still answers behavior requests" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var runtime: Runtime = .{ .replay = true };
    var request: Cell = .{ .runtime = &runtime, .snapshot = "", .text = "behavior", .options = .{ .build = .{} } };
    const first = try evaluate(a, t.io, request);
    try t.expectEqual(0, first.status);
    try t.expectEqual(1, std.mem.countScalar(u8, first.diagnostics_text, '\n'));
    request.snapshot = first.snapshot;
    var second: Runtime = .{};
    request.runtime = &second;
    const again = try evaluate(a, t.io, request);
    try t.expectEqualStrings("", again.diagnostics_text);
    try t.expectEqualStrings(first.output, again.output);
}
