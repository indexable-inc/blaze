//! A direct call authorizes one operation in the current project. The guest
//! gets only its answer on stdin. No program output can request more power.
const std = @import("std");
const commands = @import("../project/commands.zig");
const lexer = @import("../rust/syntax/lexer.zig");
const Rows = @import("../project/rows.zig").Rows;
const eq = @import("../fast/command.zig").eq;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;
pub const capacity = 1 << 20;

const command_capacity = 16 << 20;
const Call = union(enum) { commands, check, packages, build: ?S, @"test": ?S, sig: S };
pub const Request = struct {
    call: Call,
    chain: S,
    argument: S,
    rename: ?commands.Rename = null,
    result: enum { rows, preview, write } = .rows,
    terminal: enum { collect, count, explain } = .collect,

    pub fn suffix(self: Request) S {
        return switch (self.terminal) {
            .collect => "\n.run()?",
            .count => "\n?",
            .explain => "",
        };
    }

    fn target(self: Request) S {
        return switch (self.call) {
            .check, .commands, .packages => "",
            .build, .@"test" => |s| s orelse "",
            .sig => |s| s,
        };
    }

    pub fn expression(self: Request, a: A) !S {
        return self.withInput(a, "std::io::stdin()", "__blaze_answer_storage");
    }

    fn withInput(self: Request, a: A, input: S, storage: S) !S {
        const arg = switch (self.call) {
            .commands, .check, .packages, .sig => self.argument,
            .build, .@"test" => if (self.argument.len == 0)
                "None"
            else
                try mem.concat(a, u8, &.{ "Some(", self.argument, ")" }),
        };
        const finish: S = switch (self.result) {
            .rows => self.suffix(),
            .preview => "",
            .write => ".write()?",
        };
        if (self.call == .commands) {
            return fmt.allocPrint(
                a,
                "let mut catalog = vec![0u8; {d}];\nlet project = blaze_rows::project::Project::new({s}, &mut catalog[..]);\nproject.commands()?{s}{s}",
                .{ command_capacity, input, self.chain, finish },
            );
        }
        return fmt.allocPrint(
            a,
            "let project = blaze_rows::project::Project::new({s}, &mut {s});\nproject.{s}({s})?{s}{s}",
            .{ input, storage, @tagName(self.call), arg, self.chain, finish },
        );
    }

    /// A live cell shows rows from the query itself. A count or a plan is its own answer.
    pub fn keepsQuery(self: Request) bool {
        return self.result == .rows and self.terminal == .collect;
    }

    pub fn liveExpression(self: Request, a: A, path: S) !S {
        // Bytes in the caller's home path must never become source.
        var file: Io.Writer.Allocating = .init(a);
        try file.writer.writeAll("std::fs::File::open(std::str::from_utf8(b\"");
        for (path) |byte| try file.writer.print("\\x{x:0>2}", .{byte});
        try file.writer.writeAll("\").map_err(|_| std::io::Error::from(std::io::ErrorKind::InvalidInput))?)?");
        // Live cells retain the query. Description checks its effects before scanning.
        var live = self;
        if (self.keepsQuery()) live.result = .preview;
        const body = try live.withInput(a, file.written(), "answer_storage");
        return fmt.allocPrint(a, "let mut answer_storage = [0u8; {d}];\n{s}", .{ capacity, body });
    }

    pub fn run(self: Request, a: A, io: Io, w: *Io.Writer) !struct { status: u8, input: S } {
        // The planner needs the source type alone. Never run a build or test to explain it.
        if (self.terminal == .explain) return .{ .status = 0, .input = try encode(self, .{ .a = a }) };
        const result: commands.Command.Result = switch (self.call) {
            .packages => return .{ .status = 0, .input = try packages(a, io, self) },
            .commands => try commands.Command.execute(
                .{ .commands = .{
                    .filter = try commandFilter(a, self.chain),
                    .collect = @import("call.zig").collect,
                } },
                io,
                w,
                .{ .a = a },
            ),
            .sig => |path| blk: {
                var rows: Rows = .{ .a = a };
                const status = try @import("sig_cmd.zig").collect(a, io, path, w, &rows);
                break :blk .{ .status = status, .rows = rows };
            },
            .check => if (self.rename) |r| blk: {
                var rows: Rows = .{ .a = a };
                const status = try commands.renameRows(io, r, w, &rows);
                break :blk .{ .status = status, .rows = rows };
            } else try commands.Command.execute(.{ .check = .{
                .dir = ".",
                .from = .kept,
                .stays = true,
            } }, io, w, .{ .a = a }),
            .build => |bin| try commands.Command.execute(.{ .build = .{
                .bins = if (bin) |*name| name[0..1] else &.{},
                .stays = true,
            } }, io, w, .{ .a = a }),
            // MCP reads the session on stdout, so capture test output.
            .@"test" => |filter| try commands.Command.execute(
                .{ .tests = .{
                    .options = .{ .capture = w, .build = .{ .stays = true } },
                    .args = if (filter) |f| &.{f} else &.{},
                } },
                io,
                w,
                .{ .a = a },
            ),
        };
        if (result.status != 0 and result.rows.items.items.len == 0) return error.ProjectCommandFailed;
        return .{ .status = result.status, .input = try encode(self, result.rows) };
    }
};

// Push a leading literal name equality into package selection. The guest
// still evaluates the original predicate and all later query operators.
fn commandFilter(a: A, chain: S) !S {
    if (!mem.startsWith(u8, chain, ".where(")) return "";
    var lex = try lexer.lex(a, chain);
    defer lex.deinit(a);
    const tags = lex.tokens.items(.tag);
    if (lex.invalid_count != 0 or
        tags.len < 9 or
        tags[3] != .dot or
        !eq(lex.slice(chain, 4), "name") or
        !eq(lex.slice(chain, 5), "==") or
        tags[6] != .str_lit or
        tags[7] != .r_paren)
    {
        return "";
    }
    return try lexer.unescapeStringLit(a, lex.slice(chain, 6), tags[6]);
}

pub fn parse(a: A, text: S) !?Request {
    if (mem.startsWith(u8, text, "commands(")) return parseProject(a, try mem.concat(a, u8, &.{ "project.", text }));
    if (!mem.startsWith(u8, text, "project.")) return null;
    return parseProject(a, text);
}

fn parseProject(a: A, text: S) !?Request {
    var lexed = try lexer.lex(a, text);
    defer lexed.deinit(a);
    const tags = lexed.tokens.items(.tag);
    if (lexed.invalid_count != 0 or tags.len < 6 or tags[3] != .l_paren) return error.InvalidProjectCall;
    const name = lexed.slice(text, 2);
    // Both plans receive only a check answer. The guest still needs its own write grant.
    const rename = eq(name, "rename");
    const choice = rename or eq(name, "fix");
    if (choice or
        (eq(name, "check") and
            tags.len >= 8 and
            tags[4] == .r_paren and
            tags[5] == .dot and
            eq(lexed.slice(text, 6), "fix")))
    {
        const next: usize = if (choice) 8 else 9;
        if (tags.len <= next or tags[next - 1] != .r_paren) return error.InvalidProjectArgument;
        if (choice) {
            if (tags[4] != .str_lit or tags[5] != .comma or tags[6] != .str_lit) return error.InvalidProjectArgument;
        } else if (tags[7] != .l_paren) return error.InvalidProjectArgument;
        const write = tags[next] != .eof;
        if (write and
            (tags.len != next + 5 or
                tags[next] != .dot or
                !eq(lexed.slice(text, next + 1), "write") or
                tags[next + 2] != .l_paren or
                tags[next + 3] != .r_paren))
        {
            return error.UnsupportedProjectQuery;
        }
        if (rename) return .{
            .call = .check,
            .argument = "",
            .chain = ".fix()?",
            .result = if (write) .write else .preview,
            .rename = .{
                .id = try lexer.unescapeStringLit(a, lexed.slice(text, 4), tags[4]),
                .label = try lexer.unescapeStringLit(a, lexed.slice(text, 6), tags[6]),
            },
        };
        const plan: S = if (choice)
            try fmt.allocPrint(a, ".choice({s}, {s})?", .{ lexed.slice(text, 4), lexed.slice(text, 6) })
        else
            ".fix()?";
        return .{ .call = .check, .argument = "", .result = if (write) .write else .preview, .chain = plan };
    }
    const arg = if (tags[4] == .str_lit) try lexer.unescapeStringLit(a, lexed.slice(text, 4), tags[4]) else null;
    if (arg) |s| {
        if (s.len == 0 or s[0] == '-' or mem.indexOfScalar(u8, s, 0) != null) return error.InvalidProjectArgument;
    }
    const close: usize = if (arg == null) 4 else 5;
    if (tags[close] != .r_paren) return error.InvalidProjectArgument;
    const call: Call = if (eq(name, "commands") and arg == null)
        .commands
    else if (eq(name, "check") and arg == null)
        .check
    else if (eq(name, "packages") and arg == null)
        .packages
    else if (eq(name, "build"))
        .{ .build = arg }
    else if (eq(name, "test"))
        .{ .@"test" = arg }
    else if (eq(name, "sig"))
        .{ .sig = arg orelse return error.ExpectedSignaturePath }
    else
        return error.UnsupportedProjectCall;
    const starts = lexed.tokens.items(.start);
    var i = close + 1;
    var request: Request = .{
        .call = call,
        .argument = if (arg != null) lexed.slice(text, 4) else "",
        .chain = text[starts[i]..],
    };
    while (tags[i] != .eof) {
        if (tags.len - i < 5 or tags[i] != .dot or tags[i + 2] != .l_paren) return error.ExpectedProjectQuery;
        const method = lexed.slice(text, i + 1);
        if (eq(method, "count") or eq(method, "explain")) {
            if (tags.len - i != 5 or tags[i + 3] != .r_paren) return error.UnsupportedProjectQuery;
            request.terminal = if (eq(method, "count")) .count else .explain;
            break;
        }
        if (!eq(method, "where") and !eq(method, "sort") and !eq(method, "take")) return error.UnsupportedProjectQuery;
        i += 3;
        var depth: usize = 1;
        while (depth != 0) : (i += 1) {
            if (tags[i] == .eof) return error.ExpectedProjectQuery;
            if (tags[i] == .l_paren) depth += 1;
            if (tags[i] == .r_paren) depth -= 1;
        }
    }
    return request;
}

test "project query terminals preserve the chain without collecting twice" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const plan = (try parse(a, "project.test().take(1).explain()")).?;
    try testing.expect(mem.endsWith(u8, try plan.expression(a), ".take(1).explain()"));
    const count = (try parse(a, "commands().count()")).?;
    try testing.expect(mem.endsWith(u8, try count.expression(a), ".count()\n?"));
    try testing.expectError(error.UnsupportedProjectQuery, parse(a, "commands().count(1)"));
    try testing.expectError(error.UnsupportedProjectQuery, parse(a, "project.check().explain().write()"));
}

fn header(w: *Io.Writer, request: Request) !void {
    try w.writeInt(u32, 0, .little);
    try field(w, @tagName(request.call));
    try field(w, request.target());
}

fn packages(a: A, io: Io, request: Request) !S {
    const workspace = @import("../rust/package/workspace.zig");
    const graph = @import("../rust/package/mod.zig");
    var cache: graph.Cache = .{ .a = a, .io = io, .index_dir = "", .src_dir = "", .until = null };
    if (try graph.locateProject(a, &cache, ".")) |location| {
        const project = try graph.Project.open(a, &cache, location.root);
        return packageRows(a, request, location.root, project.members);
    }
    const ws = try workspace.readSelected(a, io, ".", .all);
    return packageRows(a, request, ws.dir, ws.roots);
}

fn packageRows(a: A, request: Request, root: S, members: anytype) !S {
    const workspace = @import("../rust/package/workspace.zig");
    var bytes = Io.Writer.Allocating.init(a);
    const w = &bytes.writer;
    try header(w, request);
    for (members) |pkg| {
        if (!workspace.within(root, pkg.dir)) return error.ProjectCommandFailed;
        try field(w, pkg.name);
        try field(w, if (pkg.dir.len == root.len) "." else pkg.dir[root.len + 1 ..]);
        if (bytes.written().len - 4 > capacity) return error.ProjectAnswerTooLarge;
    }
    return frame(&bytes);
}

pub fn encode(request: Request, rows: Rows) !S {
    const limit: usize = if (request.call == .commands) command_capacity else capacity;
    var bytes = Io.Writer.Allocating.init(rows.a);
    const w = &bytes.writer;
    try header(w, request);
    // Several alternatives, or several errors, can share a stale check.
    try word(w, rows.sources.count());
    for (rows.sources.values()) |source| {
        try field(w, source);
        if (bytes.written().len - 4 > limit) return error.ProjectAnswerTooLarge;
    }
    if (bytes.written().len - 4 > limit) return error.ProjectAnswerTooLarge;
    for (rows.items.items) |r| {
        try field(w, r.crate);
        try field(w, r.file);
        try w.writeInt(u32, std.math.cast(u32, r.line) orelse return error.ProjectLineOverflow, .little);
        try field(w, r.code);
        try field(w, r.message);
        try word(w, r.fixes.len);
        for (r.fixes) |fix| {
            try field(w, fix.label);
            try field(w, fix.name);
            try field(w, @tagName(fix.kind));
            try field(w, fix.scope);
            try field(w, @tagName(fix.outcome));
            try field(w, fix.removed);
            try field(w, fix.first);
            try word(w, fix.edits.len);
            if (bytes.written().len - 4 > limit) return error.ProjectAnswerTooLarge;
            for (fix.edits) |edit| {
                try field(w, edit.file);
                try word(w, edit.start);
                try word(w, edit.end);
                try field(w, edit.text);
                try word(w, rows.sources.getIndex(edit.file) orelse return error.ProjectCommandFailed);
                if (bytes.written().len - 4 > limit) return error.ProjectAnswerTooLarge;
            }
        }
        if (bytes.written().len - 4 > limit) return error.ProjectAnswerTooLarge;
    }
    return frame(&bytes);
}

fn frame(bytes: *Io.Writer.Allocating) S {
    const data = bytes.written();
    mem.writeInt(u32, data[0..4], @intCast(data.len - 4), .little);
    return data;
}

fn word(w: *Io.Writer, n: usize) !void {
    try w.writeInt(u32, std.math.cast(u32, n) orelse return error.ProjectAnswerTooLarge, .little);
}

fn field(w: *Io.Writer, s: S) !void {
    if (s.len > capacity) return error.ProjectAnswerTooLarge;
    try w.writeInt(u32, @intCast(s.len), .little);
    try w.writeAll(s);
}

test "repl project authority comes only from an explicit outer call" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try t.expect(try parse(a, "{ project.test() }") == null);
    try t.expectError(error.InvalidProjectArgument, parse(a, "project.build(path())"));
    try t.expectError(error.ExpectedProjectQuery, parse(a, "project.test(); f()"));
    const req = (try parse(a, "project.check().where(.code == \"E0507\")")).?;
    try t.expect(req.call == .check);
    try t.expectEqualStrings(".where(.code == \"E0507\")", req.chain);
    try t.expectEqualStrings("server", (try parse(a, "project.build(\"server\")")).?.call.build.?);
    try t.expectEqualStrings("parser", (try parse(a, "project.test(\"parser\")")).?.call.@"test".?);
    try t.expectError(error.InvalidProjectArgument, parse(a, "project.test(\"--list\")"));
    try t.expectEqualStrings("foo", (try parse(a, "project.sig(\"foo\")")).?.call.sig);
    var rows: Rows = .{ .a = a };
    try rows.add(.{ .crate = "a", .file = "b", .line = 7, .code = "E0507", .message = "bad" });
    try t.expectEqualStrings(
        "\x33\x00\x00\x00\x05\x00\x00\x00check\x00\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00a\x01\x00\x00\x00b\x07\x00\x00\x00\x05\x00\x00\x00E0507\x03\x00\x00\x00bad\x00\x00\x00\x00",
        try encode(req, rows),
    );
}

test "repl fix previews and writes consume only a check answer" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const preview = (try parse(a, "project.check().fix()")).?;
    const rename = (try parse(a, "project.rename(\"crate::old\", \"new\").write()")).?;
    try t.expect(rename.result == .write);
    try t.expectEqualStrings("crate::old", rename.rename.?.id);
    try t.expectEqualStrings("new", rename.rename.?.label);
    try t.expectError(error.InvalidProjectArgument, parse(a, "project.rename(id(), \"new\")"));
    try t.expect(mem.endsWith(u8, try preview.expression(a), "project.check()?.fix()?"));
    const write = (try parse(a, "project.fix(\"job.rs:12\", \"a\").write()")).?;
    try t.expect(mem.endsWith(u8, try write.expression(a), "project.check()?.choice(\"job.rs:12\", \"a\")?.write()?"));
    try t.expectError(error.InvalidProjectArgument, parse(a, "project.fix(path(), \"a\")"));
    try t.expectError(error.UnsupportedProjectQuery, parse(a, "project.check().fix().write(path)"));
    try t.expectError(error.UnsupportedProjectQuery, parse(a, "project.build().fix()"));
    var rows: Rows = .{ .a = a };
    const fix: @import("../rust/check.zig").Fix = .{
        .name = "Ok",
        .kind = .sure,
        .outcome = .checks,
        .edits = &.{.{ .file = "job.rs", .start = 0, .end = 1, .text = "Ok(x)", .original = "shared snapshot" }},
    };
    try rows.add(.{ .fixes = &.{ fix, fix } });
    const data = try encode(preview, rows);
    try t.expectEqual(1, mem.count(u8, data, "shared snapshot"));
    try t.expectEqual(2, mem.count(u8, data, "Ok(x)"));
}

test "command discovery preserves the typed query suffix" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const req = (try parse(a, "commands().where(.name == \"demo::read\").take(2)")).?;
    try testing.expect(req.call == .commands);
    try testing.expectEqualStrings(".where(.name == \"demo::read\").take(2)", req.chain);
    try testing.expectError(error.UnsupportedProjectQuery, parse(a, "commands().write()"));
}
