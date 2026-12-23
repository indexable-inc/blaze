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

const Call = union(enum) { check, build: ?S, @"test": ?S, sig: S };
pub const Request = struct {
    call: Call,
    chain: S,
    argument: S,

    fn target(self: Request) S {
        return switch (self.call) {
            .check => "",
            .build, .@"test" => |s| s orelse "",
            .sig => |s| s,
        };
    }

    pub fn expression(self: Request, a: A) !S {
        const arg = switch (self.call) {
            .check, .sig => self.argument,
            .build, .@"test" => if (self.argument.len == 0) "None" else try std.mem.concat(a, u8, &.{ "Some(", self.argument, ")" }),
        };
        return std.fmt.allocPrint(a, "let project = blaze_rows::project::Project::new(std::io::stdin(), &mut __blaze_answer_storage);\nproject.{s}({s})?{s}\n.run()?", .{ @tagName(self.call), arg, self.chain });
    }

    pub fn run(self: Request, a: A, io: Io, w: *Io.Writer) !struct { status: u8, input: S } {
        var rows: Rows = .{ .a = a };
        const status = switch (self.call) {
            .check => try commands.checkRows(io, ".", .kept, w, &rows, true),
            .build => |bin| try commands.buildRows(io, .{ .bin = bin, .stays = true }, w, &rows),
            .@"test" => |filter| try commands.runTestsRows(io, .{ .build = .{ .stays = true } }, if (filter) |f| &.{f} else &.{}, w, &rows),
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
    const arg = if (tags[4] == .str_lit) try lexer.unescapeStringLit(a, lexed.slice(text, 4), tags[4]) else null;
    if (arg) |s| if (s.len == 0 or s[0] == '-' or std.mem.indexOfScalar(u8, s, 0) != null) return error.InvalidProjectArgument;
    const close: usize = if (arg == null) 4 else 5;
    if (tags[close] != .r_paren) return error.InvalidProjectArgument;
    const call: Call = if (eq(name, "check") and arg == null) .check else if (eq(name, "build")) .{ .build = arg } else if (eq(name, "test")) .{ .@"test" = arg } else if (eq(name, "sig")) .{ .sig = arg orelse return error.ExpectedSignaturePath } else return error.UnsupportedProjectCall;
    const starts = lexed.tokens.items(.start);
    var i = close + 1;
    while (tags[i] != .eof) {
        if (tags.len - i < 5 or tags[i] != .dot or tags[i + 2] != .l_paren) return error.ExpectedProjectQuery;
        const method = lexed.slice(text, i + 1);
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

pub fn encode(request: Request, rows: Rows) !S {
    var bytes = Io.Writer.Allocating.init(rows.a);
    const w = &bytes.writer;
    try w.writeInt(u32, 0, .little);
    try field(w, @tagName(request.call));
    try field(w, request.target());
    if (bytes.written().len - 4 > capacity) return error.ProjectAnswerTooLarge;
    for (rows.items.items) |r| {
        try field(w, r.crate);
        try field(w, r.file);
        try w.writeInt(u32, std.math.cast(u32, r.line) orelse return error.ProjectLineOverflow, .little);
        try field(w, r.code);
        try field(w, r.message);
        if (bytes.written().len - 4 > capacity) return error.ProjectAnswerTooLarge;
    }
    const data = bytes.written();
    std.mem.writeInt(u32, data[0..4], @intCast(data.len - 4), .little);
    return data;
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
    try t.expectEqualStrings("\x2b\x00\x00\x00\x05\x00\x00\x00check\x00\x00\x00\x00\x01\x00\x00\x00a\x01\x00\x00\x00b\x07\x00\x00\x00\x05\x00\x00\x00E0507\x03\x00\x00\x00bad", try encode(req, rows));
}
