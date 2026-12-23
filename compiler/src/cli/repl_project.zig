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
pub const capacity = 1 << 20;

const Call = union(enum) { check, packages, build: ?S, @"test": ?S, sig: S };
pub const Request = struct {
    call: Call,
    chain: S,
    argument: S,
    result: enum { rows, preview, write, count } = .rows,

    fn target(self: Request) S {
        return switch (self.call) {
            .check, .packages => "",
            .build, .@"test" => |s| s orelse "",
            .sig => |s| s,
        };
    }

    pub fn expression(self: Request, a: A) !S {
        return self.withInput(a, "std::io::stdin()", "__blaze_answer_storage");
    }

    fn withInput(self: Request, a: A, input: S, storage: S) !S {
        const arg = switch (self.call) {
            .check, .packages, .sig => self.argument,
            .build, .@"test" => if (self.argument.len == 0) "None" else try std.mem.concat(a, u8, &.{ "Some(", self.argument, ")" }),
        };
        const finish: S = switch (self.result) {
            .rows => "\n.run()?",
            .count => "\n.count()?",
            .preview => "",
            .write => ".write()?",
        };
        return std.fmt.allocPrint(a, "let project = blaze_rows::project::Project::new({s}, &mut {s});\nproject.{s}({s})?{s}{s}", .{ input, storage, @tagName(self.call), arg, self.chain, finish });
    }

    pub fn liveExpression(self: Request, a: A, path: S) !S {
        // Bytes in the caller's home path must never become source.
        var file: Io.Writer.Allocating = .init(a);
        try file.writer.writeAll("std::fs::File::open(std::str::from_utf8(b\"");
        for (path) |byte| try file.writer.print("\\x{x:0>2}", .{byte});
        try file.writer.writeAll("\").map_err(|_| std::io::Error::from(std::io::ErrorKind::InvalidInput))?)?");
        // Live cells retain the query. Description checks its effects before scanning.
        var live = self;
        if (live.result == .rows) live.result = .preview;
        const body = try live.withInput(a, file.written(), "answer_storage");
        return std.fmt.allocPrint(a, "let mut answer_storage = [0u8; {d}];\n{s}", .{ capacity, body });
    }

    pub fn run(self: Request, a: A, io: Io, w: *Io.Writer) !struct { status: u8, input: S } {
        var rows: Rows = .{ .a = a };
        const status = switch (self.call) {
            .packages => return .{ .status = 0, .input = try packages(a, io, self) },
            .check => try commands.checkRows(io, ".", .kept, w, &rows, true),
            .build => |bin| try commands.buildRows(io, .{ .bin = bin, .stays = true }, w, &rows),
            // This process's own stdout is not for test programs: `blaze mcp` reads the session there.
            .@"test" => |filter| try commands.runTestsRows(io, .{ .capture = w, .build = .{ .stays = true } }, if (filter) |f| &.{f} else &.{}, w, &rows),
            .sig => |path| try @import("sig_cmd.zig").collect(a, io, path, w, &rows),
        };
        if (status != 0 and rows.items.items.len == 0) return error.ProjectCommandFailed;
        return .{ .status = status, .input = try encode(self, rows) };
    }
};

pub fn parse(a: A, text: S) !?Request {
    if (!std.mem.startsWith(u8, text, "project.")) return null;
    var lexed = try lexer.lex(a, text);
    defer lexed.deinit(a);
    const tags = lexed.tokens.items(.tag);
    if (lexed.invalid_count != 0 or tags.len < 6 or tags[3] != .l_paren) return error.InvalidProjectCall;
    const name = lexed.slice(text, 2);
    // Both plans receive only a check answer. The guest still needs its own write grant.
    const choice = eq(name, "fix");
    if (choice or (eq(name, "check") and tags.len >= 8 and tags[4] == .r_paren and tags[5] == .dot and eq(lexed.slice(text, 6), "fix"))) {
        const next: usize = if (choice) 8 else 9;
        if (tags.len <= next or tags[next - 1] != .r_paren) return error.InvalidProjectArgument;
        if (choice) {
            if (tags[4] != .str_lit or tags[5] != .comma or tags[6] != .str_lit) return error.InvalidProjectArgument;
        } else if (tags[7] != .l_paren) return error.InvalidProjectArgument;
        const write = tags[next] != .eof;
        if (write and (tags.len != next + 5 or tags[next] != .dot or !eq(lexed.slice(text, next + 1), "write") or tags[next + 2] != .l_paren or tags[next + 3] != .r_paren)) return error.UnsupportedProjectQuery;
        const plan: S = if (choice) try std.fmt.allocPrint(a, ".choice({s}, {s})?", .{ lexed.slice(text, 4), lexed.slice(text, 6) }) else ".fix()?";
        return .{ .call = .check, .argument = "", .result = if (write) .write else .preview, .chain = plan };
    }
    const arg = if (tags[4] == .str_lit) try lexer.unescapeStringLit(a, lexed.slice(text, 4), tags[4]) else null;
    if (arg) |s| if (s.len == 0 or s[0] == '-' or std.mem.indexOfScalar(u8, s, 0) != null) return error.InvalidProjectArgument;
    const close: usize = if (arg == null) 4 else 5;
    if (tags[close] != .r_paren) return error.InvalidProjectArgument;
    const call: Call = if (eq(name, "check") and arg == null) .check else if (eq(name, "packages") and arg == null) .packages else if (eq(name, "build")) .{ .build = arg } else if (eq(name, "test")) .{ .@"test" = arg } else if (eq(name, "sig")) .{ .sig = arg orelse return error.ExpectedSignaturePath } else return error.UnsupportedProjectCall;
    const starts = lexed.tokens.items(.start);
    var i = close + 1;
    while (tags[i] != .eof) {
        if (tags.len - i < 5 or tags[i] != .dot or tags[i + 2] != .l_paren) return error.ExpectedProjectQuery;
        const method = lexed.slice(text, i + 1);
        if (eq(method, "count") and tags[i + 3] == .r_paren and tags[i + 4] == .eof) {
            return .{ .call = call, .argument = if (arg != null) lexed.slice(text, 4) else "", .chain = text[starts[close + 1]..starts[i]], .result = .count };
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
    return .{ .call = call, .argument = if (arg != null) lexed.slice(text, 4) else "", .chain = text[starts[close + 1]..] };
}

fn header(w: *Io.Writer, request: Request) !void {
    try w.writeInt(u32, 0, .little);
    try field(w, @tagName(request.call));
    try field(w, request.target());
}

fn packages(a: A, io: Io, request: Request) !S {
    const workspace = @import("../rust/package/workspace.zig");
    const ws = try workspace.readSelected(a, io, ".", .all);
    var bytes = Io.Writer.Allocating.init(a);
    const w = &bytes.writer;
    try header(w, request);
    for (ws.roots) |pkg| {
        if (!workspace.within(ws.dir, pkg.dir)) return error.ProjectCommandFailed;
        try field(w, pkg.name);
        try field(w, if (pkg.dir.len == ws.dir.len) "." else pkg.dir[ws.dir.len + 1 ..]);
        if (bytes.written().len - 4 > capacity) return error.ProjectAnswerTooLarge;
    }
    return frame(&bytes);
}

pub fn encode(request: Request, rows: Rows) !S {
    var bytes = Io.Writer.Allocating.init(rows.a);
    const w = &bytes.writer;
    try header(w, request);
    // Several alternatives, or several errors, can share a stale check.
    try word(w, rows.sources.count());
    for (rows.sources.values()) |source| {
        try field(w, source);
        if (bytes.written().len - 4 > capacity) return error.ProjectAnswerTooLarge;
    }
    if (bytes.written().len - 4 > capacity) return error.ProjectAnswerTooLarge;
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
            if (bytes.written().len - 4 > capacity) return error.ProjectAnswerTooLarge;
            for (fix.edits) |edit| {
                try field(w, edit.file);
                try word(w, edit.start);
                try word(w, edit.end);
                try field(w, edit.text);
                try word(w, rows.sources.getIndex(edit.file) orelse return error.ProjectCommandFailed);
                if (bytes.written().len - 4 > capacity) return error.ProjectAnswerTooLarge;
            }
        }
        if (bytes.written().len - 4 > capacity) return error.ProjectAnswerTooLarge;
    }
    return frame(&bytes);
}

fn frame(bytes: *Io.Writer.Allocating) S {
    const data = bytes.written();
    std.mem.writeInt(u32, data[0..4], @intCast(data.len - 4), .little);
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
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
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
    try t.expectEqualStrings("\x33\x00\x00\x00\x05\x00\x00\x00check\x00\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00a\x01\x00\x00\x00b\x07\x00\x00\x00\x05\x00\x00\x00E0507\x03\x00\x00\x00bad\x00\x00\x00\x00", try encode(req, rows));
}

test "repl fix previews and writes consume only a check answer" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const preview = (try parse(a, "project.check().fix()")).?;
    try t.expect(std.mem.endsWith(u8, try preview.expression(a), "project.check()?.fix()?"));
    const write = (try parse(a, "project.fix(\"job.rs:12\", \"a\").write()")).?;
    try t.expect(std.mem.endsWith(u8, try write.expression(a), "project.check()?.choice(\"job.rs:12\", \"a\")?.write()?"));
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
    try t.expectEqual(1, std.mem.count(u8, data, "shared snapshot"));
    try t.expectEqual(2, std.mem.count(u8, data, "Ok(x)"));
}
