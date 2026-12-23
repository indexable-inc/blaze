//! One ordinary package per cell. Grants affect execution only.
const std = @import("std");
const sources = @import("sources");
const commands = @import("../project/commands.zig");
const common = @import("../fast/command.zig");
const publication = @import("../store/publication.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

pub const Pipe = @import("pipe.zig").Pipe;
const ev = @import("../project/events.zig");
const Batch = @import("cell_events.zig").Batch;
const behavior = @import("behavior.zig");
const Rows = @import("../project/rows.zig").Rows;
const project = @import("repl_project.zig");
const session = @import("repl_session.zig");
pub const File = struct { path: S, text: S };
const channel_manifest = 3 + sources.rows.len;
const file_count = channel_manifest + 1 + sources.channel.len;
const Files = [file_count]File;
const generated_source = @import("../rust/live_source.zig");
const prefix = generated_source.Start.eval(null);
const query_prefix = generated_source.Start.eval(project.capacity);
const suffix = "\n}) }\n";
const manifest = generated_source.manifest;

fn generate(a: A, expr: S) !Files {
    return package(a, expr, false);
}

fn package(a: A, expr: S, query: bool) !Files {
    const head = if (query) query_prefix else prefix;
    var files: Files = undefined;
    files[0] = .{ .path = "Cargo.toml", .text = comptime manifest("cell") ++ "[dependencies]\nblaze-rows = { path = \"blaze-rows\" }\n" };
    files[1] = .{ .path = generated_source.main_file, .text = try std.mem.concat(a, u8, &.{ head, expr, suffix }) };
    files[2] = .{ .path = "blaze-rows/Cargo.toml", .text = comptime manifest("blaze-rows") ++ "[dependencies]\nblaze-channel = { path = \"../blaze-channel\" }\n" };
    for (sources.rows, files[3..channel_manifest]) |row, *file| {
        file.* = .{ .path = try std.mem.concat(a, u8, &.{ "blaze-rows/src/", row.name }), .text = row.text };
    }
    files[channel_manifest] = .{ .path = "blaze-channel/Cargo.toml", .text = comptime manifest("blaze-channel") };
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

pub fn generatedFiles(a: A, files: []const File) ![]const S {
    const paths = try a.alloc(S, files.len);
    for (files, paths) |file, *path| path.* = file.path;
    return paths;
}

fn prepare(a: A, io: Io, expr: S, query: bool, rows: *Rows, deps: S) !S {
    var files = try package(a, expr, query);
    if (deps.len != 0) files[0].text = try std.mem.concat(a, u8, &.{ files[0].text, deps });
    if (files[1].text.len > 64 << 20) return error.SessionTooLarge;
    if (rows.replay) |*replay| replay.generated = try generatedFiles(a, files[2..]);
    return publish(a, io, &files, key(&files, sources.version));
}

pub fn publish(a: A, io: Io, files: []const File, digest: [32]u8) !S {
    const dir = try std.fs.path.join(a, &.{ try commands.userHome(), ".blaze/eval", &std.fmt.bytesToHex(digest, .lower), "cell" });
    for (files) |file| {
        const path = try std.fs.path.join(a, &.{ dir, file.path });
        // Preserve the build's input stamps on a hit.
        const old = Io.Dir.cwd().readFileAlloc(io, path, a, .limited(file.text.len + 1)) catch |err| if (err == error.FileNotFound) null else return err;
        if (old) |bytes| if (common.eq(bytes, file.text)) continue;
        try publication.write(io, .cwd(), path, &.{file.text}, .{ .make_path = true, .kind = .private });
    }
    return dir;
}

pub const limit = (64 << 20) - prefix.len - suffix.len;
pub const Result = struct { report: S = "", events: []const ev.Event = &.{}, say: bool = true, did: []const behavior.Did = &.{}, status: u8, diagnostics_text: S, output: S = "", snapshot: ?S = null };
/// Says why a cell was refused before the compiler read it.
pub fn refuse(w: *Io.Writer, err: anyerror) !void {
    if (session.advice(err)) |text| try w.print("blaze: {t}: {s}\n", .{ err, text }) else try w.print("blaze: {t}\n", .{err});
}

pub const Runtime = @import("live_runtime.zig").Runtime;
const Active = @import("live_runtime.zig").Active;

pub const Cell = struct {
    batch: ?*Batch = null,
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
pub fn capture(a: A, io: Io, dir: S) !Io.File {
    var id: [16]u8 = undefined;
    io.random(&id);
    const path = try std.fs.path.join(a, &.{ dir, &std.fmt.bytesToHex(id, .lower) });
    const file = try Io.Dir.cwd().createFile(io, path, .{ .read = true, .exclusive = true, .permissions = if (@import("builtin").os.tag == .windows) .default_file else .fromMode(0o600) });
    errdefer file.close(io);
    try Io.Dir.cwd().deleteFile(io, path);
    return file;
}

pub fn readOutput(a: A, io: Io, file: Io.File) !S {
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
    if (std.mem.cutPrefix(u8, text, "call ")) |line| {
        const result = try @import("call.zig").session(a, io, cell, line);
        return commandResult(cell, result);
    }
    const accepted = record.take(text);
    for (cell.behaviors) |spec| if (!record.set(spec)) return error.InvalidBehavior;
    const input = accepted orelse behavior.Choice{ .text = text, .did = &.{} };
    const imports = @import("import.zig");
    if (cell.snapshot != null) {
        if (try imports.declaration(a, input.text)) |binding| {
            if (record.imports.len >= 256) return error.SessionTooLarge;
            for (record.imports) |old| if (common.eq(old.alias, binding.alias))
                return commandResult(cell, .{ .status = 2, .diagnostics_text = "Choose a fresh name for this import.\n" });
            record.imports = try std.mem.concat(a, imports.Binding, &.{ record.imports, &.{binding} });
            return commandResult(cell, .{ .status = 0, .snapshot = try record.save(a), .diagnostics_text = "" });
        }
        var log: Io.Writer.Allocating = .init(a);
        const deps = imports.dependencies(a, io, input.text, record.imports, &log.writer) catch |failure| {
            try log.writer.print("Cannot import source ({t}).\n", .{failure});
            return commandResult(cell, .{ .status = 2, .diagnostics_text = log.written() });
        };
        if (deps) |entries| {
            var isolated = cell;
            isolated.options = .{ .build = .{}, .restricted = true, .input = "" };
            var answer = try respond(Native{ .deps = entries }, a, io, isolated, &record, input);
            answer.snapshot = try record.save(a);
            return commandResult(cell, answer);
        }
    }
    var hint: S = "";
    const shadowed = if (cell.runtime) |runtime| if (runtime.active) |live| live.compiler.hasBinding(input.text) else false else false;
    if (!shadowed and (record.declarations.len == 0 or std.mem.find(u8, input.text, "::") != null)) {
        if (try @import("command_index.zig").plan(a, io, input.text)) |plan| switch (plan) {
            .program => |m| {
                var run = cell.options;
                run.build.dir = m.dir;
                run.build.stays = true;
                run.restricted = true;
                if (cell.interactive) run.input = "";
                return commandResult(cell, try execute(a, io, cell, run, 0, &.{}));
            },
            .direct => |target| return commandResult(cell, try @import("call.zig").invoke(a, io, cell, target, &.{}, &.{})),
            .dependencies => |deps| return commandResult(cell, try respond(Native{ .deps = deps }, a, io, cell, &record, input)),
            .unknown => |suggestions| hint = suggestions,
        };
    }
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
    if (active) |live| {
        const clock = &cell.runtime.?.clock;
        var local: Batch = .{ .a = a, .id = if (cell.batch) |batch| batch.id else try std.math.add(u32, clock.cells, 1) };
        if (cell.batch == null) {
            clock.cells = local.id;
            try local.add(.{ .Started = .{ .by = "cli", .source = cell.text } });
        }
        const started = Io.Clock.awake.now(io);
        var request = cell;
        request.batch = cell.batch orelse &local;
        var result = try liveCell(a, io, request, live, &record, input);
        if (result.status != 0 and hint.len != 0) try request.batch.?.problem(hint);
        if (cell.batch == null) result.events = try local.finish(clock, elapsed(io, started));
        return result;
    }

    var result = respond(Native{}, a, io, cell, &record, input) catch |err| blk: {
        if (err == error.InvalidBehavior) break :blk Result{ .status = 2, .diagnostics_text = behavior.usage ++ "\n" };
        if (!announce) return err;
        var log: Io.Writer.Allocating = .init(a);
        try refuse(&log.writer, err);
        break :blk Result{ .status = 2, .diagnostics_text = log.written() };
    };
    if (result.status != 0 and hint.len != 0) result.diagnostics_text = try std.mem.concat(a, u8, &.{ result.diagnostics_text, hint });
    if (announce) result.diagnostics_text = try std.mem.concat(a, u8, &.{ "Live session unavailable. Replaying items and literal bindings only.\n", result.diagnostics_text });
    if (cell.snapshot != null and result.snapshot == null) result.snapshot = try record.save(a);
    return result;
}

fn commandResult(cell: Cell, result: Result) !Result {
    if (cell.batch) |batch| {
        try batch.output(.Out, result.output);
        if (result.status == 2) {
            try batch.problem(result.diagnostics_text);
            batch.ending = .Refused;
        } else {
            try batch.output(.Err, result.diagnostics_text);
            if (result.report.len != 0) try batch.callValue(result.report);
            if (result.status != 0) batch.ending = .{ .Failed = .{ .ty = "Call", .message = if (result.report.len == 0) "Call failed" else "Call returned an error" } };
        }
    }
    return result;
}

fn elapsed(io: Io, started: Io.Timestamp) u64 {
    return @intCast(@divTrunc(@max(0, started.durationTo(Io.Clock.awake.now(io)).nanoseconds), 1000));
}

fn liveCell(a: A, io: Io, cell: Cell, live: *Active, record: *behavior.Record, input: behavior.Choice) !Result {
    defer live.abandon();
    const batch = cell.batch.?;
    var result = respond(Native{ .active = live, .id = batch.id, .audit_replay = batch.audit_replay }, a, io, cell, record, input) catch |err| blk: {
        try batch.failure(err);
        break :blk Result{ .status = 2, .diagnostics_text = "" };
    };
    if (cell.snapshot != null and result.snapshot == null) result.snapshot = try record.save(a);
    result.say = record.say();
    return result;
}

const Native = struct {
    deps: S = "",
    id: u32 = 0,
    active: ?*Active = null,
    audit_replay: bool = false,
    fn check(self: Native, a: A, io: Io, options: *commands.RunOptions, expr: S, query: bool, w: *Io.Writer, rows: *Rows) !u8 {
        if (self.active) |live| return live.check(self.id, expr, rows, self.audit_replay);
        options.build.dir = try prepare(a, io, expr, query, rows, self.deps);
        return commands.checkRows(io, options.build.dir, .kept, w, rows, true);
    }
    fn run(self: Native, a: A, io: Io, cell: Cell, options: commands.RunOptions, _: S, project_status: u8, _: usize) !Result {
        if (self.active) |live| {
            try cell.batch.?.beforeRun(live.ready orelse return error.InvalidSession);
            const reply = try live.run(cell.seconds);
            try cell.batch.?.reply(reply, live.ready.?.type_name orelse "()", false);
            return .{ .status = if (reply.status == .ok) project_status else 1, .diagnostics_text = "" };
        }
        return execute(a, io, cell, options, project_status, &.{});
    }
};

fn respond(driver: anytype, a: A, io: Io, cell: Cell, record: *behavior.Record, input: behavior.Choice) !Result {
    const text = input.text;
    if (cell.batch) |batch| {
        if (try record.sample(a, text)) |settings| {
            try batch.value("Behavior", settings);
            return .{ .status = 0, .diagnostics_text = "" };
        }
    } else if (try record.show(a, text)) |line| return .{ .status = 0, .output = line, .diagnostics_text = "" };
    const active = if (@TypeOf(driver) == Native) driver.active else @as(?*Active, null);
    if (active) |live| {
        if (common.eq(text, "undo()")) {
            if (!try live.undo()) return error.NoEarlierCell;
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
        if (req.result == .write and run.write.len == 0 and cell.batch != null) {
            try cell.batch.?.add(.{ .Refused = .{ .touch = .{ .act = .Write, .target = "." }, .grant = "fs=rw:." } });
            cell.batch.?.ending = .Refused;
            return .{ .status = 2, .diagnostics_text = "" };
        }
        if (req.result == .write and run.write.len == 0) return .{ .status = 2, .diagnostics_text = "project: .write() needs blaze eval --grant fs=rw:PATH for the directory containing the files\n" };
        try @import("../project/confined.zig").supported();
    }
    const answer_path = if (active != null and request != null) try std.fs.path.join(a, &.{ active.?.compiler.dir, "answer" }) else null;
    const before = try session.restore(a, record.declarations);
    const earlier = std.mem.countScalar(u8, before, 10);
    const body = decl orelse text;
    var plan = behavior.Plan.init(a, body, if (active != null) 0 else prefix.len + before.len);
    plan.live = active != null;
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
            plan.start = if (answer_path != null) value.len else query_prefix.len + before.len + value.len;
            if (req.result == .rows) plan.start -= query.chain.len + query.suffix().len;
            break :blk value;
        } else plan.body;
        expr = try std.mem.concat(a, u8, &.{ before, generated });
        // Reserve one check for the batch. Only the original cell is free.
        var rows: Rows = .{ .a = a, .cell = .{ .enabled = record.enabled(), .start = plan.start, .end = plan.start + (plan.body.len - plan.skip), .limit = if (rounds == 4) 0 else remaining -| 1 } };
        var log = Io.Writer.Allocating.init(a);
        if (request != null) rows.input = .{ .text = plan.body, .start = plan.start, .skip = plan.skip };
        if (active == null) rows.replay = .{ .expr = expr, .earlier = earlier, .input = rows.input };
        const status = try driver.check(a, io, &run, expr, request != null, &log.writer, &rows);
        if (status == 0) break;
        if (rounds == 0 and active == null) {
            try rendered.writer.writeAll(log.written());
            if (!std.mem.endsWith(u8, rendered.written(), "\n")) try rendered.writer.writeByte('\n');
        }
        remaining -= rows.tried;
        if (rounds == 4 or remaining == 0 or !try plan.advance(record, rows.items.items, if (cell.snapshot == null and active == null) cell.eval_flags else null)) {
            if (active) |live| try cell.batch.?.refused(&live.compiler, live.faults, plan, rows.items.items);
            try rendered.writer.writeAll(plan.tried.written());
            return .{ .status = status, .diagnostics_text = rendered.written() };
        }
        rounds += 1;
        remaining -= 1;
    }
    var project_log: S = "";
    var answer = Io.Writer.Allocating.init(a);
    if (cell.batch) |batch| try batch.edited(plan.did.items);
    if (active == null and plan.did.items.len != 0 and !cell.json and record.say()) {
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
            if (active != null) return err;
            try rendered.writer.writeAll(log.written());
            try rendered.writer.print("project: {t}\n", .{err});
            return .{ .status = 2, .diagnostics_text = rendered.written() };
        };
        project_status = result.status;
        // The log has what the test programs printed, which is a part of the answer.
        const tested = req.call == .@"test";
        // An incomplete row carries the error name. The log has the remedy.
        if (cell.batch) |batch| {
            if (tested) try batch.output(.Out, log.written());
            if (project_status == 2) try batch.problem("IncompleteProjectQuery");
        } else if (project_status == 2) {
            project_log = log.written();
        } else if (tested) {
            const to = cell.stream_writer orelse &answer.writer;
            try to.writeAll(log.written());
            try to.flush();
        }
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

pub fn execute(a: A, io: Io, cell: Cell, options: commands.RunOptions, project_status: u8, args: []const S) !Result {
    var rendered = Io.Writer.Allocating.init(a);
    var run = options;
    const captured = if (!cell.stream_stdout and @import("builtin").os.tag != .windows) try capture(a, io, run.build.dir) else null;
    run.output = captured orelse options.output;
    defer if (captured) |file| file.close(io);
    const errors = if (captured != null) try capture(a, io, run.build.dir) else null;
    defer if (errors) |file| file.close(io);
    run.errors = errors orelse options.errors;
    const status = commands.run(io, run, args, &rendered.writer) catch |err| blk: {
        if (err != error.GapConfinedRunner and err != error.GapLandlock) return err;
        try rendered.writer.print("blaze eval cannot confine this program ({t})\n", .{err});
        break :blk @as(u8, 2);
    };
    if (errors) |file| try rendered.writer.writeAll(try readOutput(a, io, file));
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
    try t.expectEqualStrings("src/main.bl", files[1].path);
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

test "eval tries two imports together, never runs trials and keeps the original error" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Use the real diagnostic and trial paths with a self-contained crate.
    // A cell finds a name that only one item has. The older form asks for its import.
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
            // Only what stands after the first line is the person's.
            var padding: [prefix.len]u8 = undefined;
            for (prefix, &padding) |c, *x| x.* = if (c == '\n') c else ' ';
            const c = try front.add(.{ .symbols = front.symbols, .name = "cell", .file = "src/main.bl", .source = try std.mem.concat(alloc, u8, &.{ &padding, expr }), .id = @fromBackingInt(0), .read = read, .edition = .blaze });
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
                if (!try rows.reserveTrial("src/main.bl")) break;
                self.trials += 1;
                try rows.add(.{ .fixes = &.{.{
                    .producer = .wrap,
                    .kind = .sure,
                    .outcome = .then,
                    .first = "later",
                    .name = "Some(..)",
                    .edits = &.{.{ .file = "src/main.bl", .original = source, .start = prefix.len, .end = prefix.len + expr.len, .text = try std.mem.concat(alloc, u8, &.{ "Some(", expr, ")" }) }},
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

/// Check the actual file tree with the ordinary package loader, including dependencies.
pub fn checkTemplate(a: A, files: []const File) !void {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for (files) |file| {
        if (std.mem.endsWith(u8, file.path, "Cargo.toml")) {
            const expected = comptime "edition = \"" ++ generated_source.edition.name() ++ "\"";
            try t.expect(std.mem.find(u8, file.text, expected) != null);
        } else {
            try t.expect(std.mem.endsWith(u8, file.path, ".bl"));
            try generated_source.expectTemplate(a, file.path, file.text);
        }
        if (std.fs.path.dirname(file.path)) |dir| try tmp.dir.createDirPath(t.io, dir);
        try tmp.dir.writeFile(t.io, .{ .sub_path = file.path, .data = file.text });
    }
    var log: Io.Writer.Allocating = .init(a);
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var driver = try commands.Persistent.init(t.io);
    defer driver.deinit();
    try driver.loadTestLibrary(dir);
    driver.enter();
    defer driver.exit();
    const status = try commands.check(t.io, dir, .kept, &log.writer);
    if (status != 0) std.debug.print("{s}", .{log.written()});
    try t.expectEqual(0, status);
}

test "cell edition checks eval and project templates with embedded rows and channel" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try checkTemplate(a, &try generate(a, "let n = 2; n + 1"));
    const request = (try project.parse(a, "project.check()")).?;
    try checkTemplate(a, &try package(a, try request.expression(a), true));
    try @import("../rust/flow/drops/audit.zig").expect(.{ .states = 2 });
}
