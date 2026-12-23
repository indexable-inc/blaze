//! One owner of the live runtime and the behavior record for a JSON stream.
const std = @import("std");
const engine = @import("cell.zig");
const ev = @import("../project/events.zig");
const Batch = @import("cell_events.zig").Batch;
const Io = std.Io;
const A = std.mem.Allocator;
const heap = std.heap.page_allocator;

const commands = @import("../project/commands.zig");
const executable = @import("../codegen/executable.zig");
const confined = @import("../project/confined.zig");
const S = []const u8;

pub const Pipe = struct {
    // Only images produced by this connection can run with its grants.
    const Saved = struct { target: executable.Target, bytes: S };
    images: std.StringHashMapUnmanaged(Saved) = .empty,
    size_bytes: usize = 0,
    runtime: engine.Runtime = .{},
    snapshot: []const u8 = "",
    publish: ?*const fn (*anyopaque, ev.Event) anyerror!void = null,
    context: ?*anyopaque = null,

    pub fn deinit(p: *Pipe) void {
        var it = p.images.iterator();
        while (it.next()) |item| {
            heap.free(item.key_ptr.*);
            heap.free(item.value_ptr.bytes);
        }
        p.images.deinit(heap);
        p.runtime.deinit();
        heap.free(p.snapshot);
    }
    pub fn nextCell(p: *const Pipe) u32 {
        return p.runtime.clock.cells +| 1;
    }
    pub fn submit(p: *Pipe, a: A, io: Io, base: engine.Cell, req: ev.Request) ![]const ev.Event {
        const clock = &p.runtime.clock;
        const start = Io.Clock.awake.now(io);
        const id = switch (req) {
            .Cell => try std.math.add(u32, clock.cells, 1),
            .Compile, .Run, .Export => 0,
            .Sample => |v| v.cell,
            .Undo => |v| v.cell,
            .Stop => return &.{},
        };
        var batch: Batch = .{ .a = a, .id = id, .audit_replay = true };
        if (req == .Cell) {
            clock.cells = id;
            const what: ev.What = .{ .Started = req.Cell };
            if (p.publish) |send| try send(p.context.?, try clock.next(id, what)) else try batch.add(what);
        }
        const response = switch (req) {
            .Compile => |v| p.compile(io, base.options.build.dir, v.function, v.target, &batch),
            .Run => |v| p.run(io, base.options, v.digest, &batch),
            .Export => |v| p.exportImage(v.digest, &batch),
            .Cell, .Sample, .Undo => p.answer(a, io, base, req, &batch),
            .Stop => unreachable,
        };
        response catch |err| try batch.failure(err);
        const ns = start.durationTo(Io.Clock.awake.now(io)).nanoseconds;
        return batch.finish(clock, @intCast(@divTrunc(@max(0, ns), 1000)));
    }
    fn compile(p: *Pipe, io: Io, base: S, function: commands.FunctionRef, triple: S, b: *Batch) !void {
        const target = executable.Target.parse(triple) orelse return error.InvalidTarget;
        const dir = try @import("call.zig").entry(b.a, io, base, function);
        var rows: @import("../project/rows.zig").Rows = .{ .a = b.a };
        var log = Io.Writer.Allocating.init(b.a);
        var result: commands.Compiled = .{ .a = b.a, .function = function };
        const status = try commands.buildRows(io, .{ .dir = dir, .stays = true, .target = target, .result = &result }, &log.writer, &rows);
        if (status != 0) {
            if (rows.items.items.len == 0) {
                const reason = std.mem.trim(u8, log.written(), " \t\r\n");
                try rows.add(.{
                    .file = function.path,
                    .code = if (status == 2) "incomplete" else "compile",
                    .message = if (reason.len == 0) "No program was produced" else reason,
                });
            }
            return b.diagnostics(rows.items.items);
        }
        const program = result.program orelse return error.ProjectCommandFailed;
        if (!p.images.contains(program.info.digest)) {
            if (program.bytes.len > (256 << 20) - p.size_bytes) return error.SessionTooLarge;
            const key = try heap.dupe(u8, program.info.digest);
            errdefer heap.free(key);
            const bytes = try heap.dupe(u8, program.bytes);
            errdefer heap.free(bytes);
            try p.images.put(heap, key, .{ .target = target, .bytes = bytes });
            p.size_bytes += bytes.len;
        }
        try b.add(.{ .Compiled = program.info });
    }

    fn exportImage(p: *Pipe, digest: S, b: *Batch) !void {
        const image = p.images.get(digest) orelse return error.InvalidTarget;
        try b.output(.Out, image.bytes);
    }

    fn run(p: *Pipe, io: Io, grants: commands.RunOptions, digest: S, b: *Batch) !void {
        const image = p.images.get(digest) orelse return error.InvalidTarget;
        if (image.target != executable.Target.host) return error.GapConfinedRunner;
        try confined.supported();
        const dir = try std.fs.path.join(b.a, &.{ try commands.userHome(), ".blaze" });
        var id: [16]u8 = undefined;
        io.random(&id);
        const path = try std.fs.path.join(b.a, &.{ dir, &std.fmt.bytesToHex(id, .lower) });
        try executable.publish(b.a, io, path, image.bytes);
        defer Io.Dir.cwd().deleteFile(io, path) catch |err| std.debug.print("program cleanup failed ({t})\n", .{err});
        const out = try engine.capture(b.a, io, dir);
        defer out.close(io);
        const errors = try engine.capture(b.a, io, dir);
        defer errors.close(io);
        var options = grants;
        options.input = "";
        options.input_file = null;
        options.output = out;
        options.errors = errors;
        const status = try commands.runFile(b.a, io, options, null, true, path, &.{});
        try b.output(.Out, try engine.readOutput(b.a, io, out));
        try b.output(.Err, try engine.readOutput(b.a, io, errors));
        if (status != 0) b.ending = .{ .Failed = .{ .ty = "ProcessExit", .message = try std.fmt.allocPrint(b.a, "{d}", .{status}) } };
    }

    const Listener = struct {
        pipe: *Pipe,
        batch: *Batch,
        at: [2]u64 = .{ 0, 0 },

        fn output(raw: *anyopaque, stream: ev.Stream, bytes: []const u8) !void {
            const self: *Listener = @ptrCast(@alignCast(raw));
            const p = self.pipe;
            const b = self.batch;
            const send = p.publish.?;
            // A repair took place before any output, including output from a
            // trial that later crashed. Drain those pending events first.
            for (b.parts.items) |part| try send(p.context.?, try p.runtime.clock.next(b.id, part));
            b.parts.clearRetainingCapacity();
            const at = &self.at[@backingInt(stream)];
            try send(p.context.?, try p.runtime.clock.next(b.id, .{ .Output = .{ .stream = stream, .bytes = bytes, .at = at.* } }));
            at.* += bytes.len;
        }
    };

    fn answer(p: *Pipe, a: A, io: Io, base: engine.Cell, req: ev.Request, b: *Batch) !void {
        const live = try p.runtime.open(io, base.options) orelse return error.LiveUnavailable;
        var listener: Listener = .{ .pipe = p, .batch = b };
        if (p.publish != null) live.host.observer = .{ .context = &listener, .output = Listener.output };
        defer live.host.observer = null;
        switch (req) {
            .Cell => |v| {
                var cell = base;
                cell.text = v.source;
                cell.runtime = &p.runtime;
                cell.batch = b;
                // Events can borrow a pending choice until the request is released.
                cell.snapshot = try a.dupe(u8, p.snapshot);
                const result = try engine.evaluate(a, io, cell);
                if (result.snapshot) |record| {
                    const next = try heap.dupe(u8, record);
                    heap.free(p.snapshot);
                    p.snapshot = next;
                }
            },
            .Undo => |v| {
                const last = live.compiler.count();
                if (last == 0) return error.NoEarlierCell;
                const latest = live.compiler.number(@intCast(last));
                if (v.cell != latest) {
                    try b.problem(try std.fmt.allocPrint(a, "Undo cell {d} first.", .{latest}));
                    b.ending = .Refused;
                } else if (!try live.undo()) return error.NoEarlierCell;
            },
            .Sample => |v| {
                defer live.abandon();
                switch (try live.compiler.addSample(v.cell, v.ask)) {
                    .faults => |faults| {
                        for (faults) |fault| try b.problem(try a.dupe(u8, fault.message));
                        b.ending = .Refused;
                    },
                    .ready => |ready| {
                        live.ready = ready;
                        try b.reply(try live.run(base.seconds), ready.type_name orelse "()", true);
                    },
                }
            },
            .Compile, .Run, .Export, .Stop => unreachable,
        }
    }
};

/// Prints the problems of an answer, for a test that got another answer than it expected.
fn explain(answer: []const ev.Event) void {
    for (answer) |event| switch (event.what) {
        .Problem => |p| std.debug.print("problem: {s}\n", .{p.message}),
        else => std.debug.print("event: {t}\n", .{event.what}),
    };
}

test "session compiles one entry twice and exports the first image after the second" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "project.bl", .data = "name: \"example\"" });
    // A test program loads no standard library, so the package has what it needs of one.
    // A parameter written as `fn() -> T` would be a callback of any type. The alias keeps it a pointer.
    const lang =
        \\#![feature(no_core, lang_items)] #![no_core]
        \\#[lang = "pointee_sized"] pub trait PointeeSized {}
        \\#[lang = "meta_sized"] pub trait MetaSized: PointeeSized {}
        \\#[lang = "sized"] pub trait Sized: MetaSized {}
        \\#[lang = "copy"] pub trait Copy {}
        \\#[lang = "drop"] pub trait Drop {}
        \\type Entry<T> = fn() -> T;
        \\#[lang = "start"] fn begin<T>(move main: Entry<T>, move count: isize, move words: *const *const u8, move signal: u8) -> isize { 0 }
        \\pub type Option<T> { #[lang = "None"] None | #[lang = "Some"] Some(T) }
        \\use Option::*;
        \\
    ;
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.bl", .data = lang ++ "pub fn start() {}" });
    var hash: [32]u8 = undefined;
    std.crypto.hash.Blake3.hash("pub fn start() {}", &hash, .{});
    const function: commands.FunctionRef = .{ .path = "example::start", .digest = &std.fmt.bytesToHex(hash, .lower) };
    const base: engine.Cell = .{ .text = "", .options = .{ .build = .{ .dir = try tmp.dir.realPathFileAlloc(t.io, ".", a) } } };
    var p: Pipe = .{};
    defer p.deinit();
    var first: S = "";
    for ([_]executable.Target{ .aarch64_linux, .x86_64_linux }) |target| {
        const answer = try p.submit(a, t.io, base, .{ .Compile = .{ .function = function, .target = target.triple() } });
        errdefer explain(answer);
        try t.expect(answer[0].what == .Compiled);
        const info = answer[0].what.Compiled;
        try t.expectEqualStrings(target.triple(), info.target);
        try t.expect(info.functions.len > 0);
        try t.expect(!std.mem.eql(u8, first, info.digest));
        if (first.len == 0) first = info.digest;
    }
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.bl", .data = lang ++ "pub fn start() { let changed = 1; }" });
    const stale = try p.submit(a, t.io, base, .{ .Compile = .{ .function = function, .target = executable.Target.aarch64_linux.triple() } });
    errdefer explain(stale);
    try t.expect(stale[0].what == .Problem);
    try t.expect(std.mem.find(u8, stale[0].what.Problem.message, "function changed") != null);
    const exported = try p.submit(a, t.io, base, .{ .Export = .{ .digest = first } });
    try t.expectEqualStrings("\x7fELF", exported[0].what.Output.bytes[0..4]);
    // `project/wrappers.zig` offers `Some(..)` for the last expression of a block.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.bl", .data = lang ++ "pub fn start() { let _ = pick(); } fn pick() -> Option<u32> { 1u32 }" });
    const failed = try p.submit(a, t.io, base, .{ .Compile = .{ .function = function, .target = executable.Target.aarch64_linux.triple() } });
    errdefer explain(failed);
    try t.expect(failed[0].what == .Problem);
    const problem = failed[0].what.Problem;
    try t.expect(problem.fixes.len > 0);
    const edit = problem.fixes[0].edits[0];
    try t.expect(edit.at.source == .File);
    try t.expectEqualStrings("Some(1u32)", edit.new);
    try t.expect(failed[failed.len - 1].what.Ended.how == .Refused);
}
