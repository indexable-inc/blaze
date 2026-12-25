//! The Model Context Protocol as a machine: bytes in, bytes out, no process, file or clock.
//! It speaks the revisions that begin with `initialize`, because there a connection is a session, and a session of
//! cells is what it serves. Revision 2026-07-28 has no such session: a server may not relate two requests of one
//! connection. A client of both kinds asks `server/discover` first and must get an error that is not one of the new
//! revision's own, and then goes on with `initialize`.
const std = @import("std");
const A = std.mem.Allocator;
const S = []const u8;
const Value = std.json.Value;
const Did = @import("behavior.zig").Did;
const Sample = @import("../project/events.zig").Sample;
const fmt = std.fmt;
const json = std.json;
const mem = std.mem;

/// Newest first. 2025-03-26 is left out: it demands batches, which the next one removed.
pub const revisions = [_]S{ "2025-11-25", "2025-06-18", "2024-11-05" };
/// Of one line, without its end.
pub const limit = 4 << 20;
/// Calls that wait while a cell runs.
pub const queue = 64;

const Code = enum(i32) { parse = -32700, request = -32600, method = -32601, params = -32602 };
const Method = enum { initialize, ping, @"tools/list", @"tools/call" };

/// Both belong to the machine: `id` until `finish`, `code` until the call after.
pub const Call = struct { id: S, code: S };
pub const About = struct {
    version: S,
    description: S,
    /// A cell may change files, or reach the network.
    writes: bool = false,
    net: bool = false,
};

pub const Machine = struct {
    a: A,
    about: About,
    /// What to send. The caller empties it.
    out: std.Io.Writer.Allocating,
    line: std.ArrayList(u8) = .empty,
    /// Set from where a line is too long to its end.
    over: ?Seek = null,
    ready: bool = false,
    waiting: std.ArrayList(Call) = .empty,
    running: ?Call = null,
    /// The client no longer wants the answer of `running`.
    stopping: bool = false,

    pub fn init(a: A, about: About) Machine {
        return .{ .a = a, .about = about, .out = .init(a) };
    }

    pub fn deinit(m: *Machine) void {
        if (m.running) |c| m.drop(c);
        for (m.waiting.items) |c| m.drop(c);
        m.waiting.deinit(m.a);
        m.line.deinit(m.a);
        if (m.over) |*s| s.scanner.deinit();
        m.out.deinit();
    }

    fn drop(m: *Machine, c: Call) void {
        m.a.free(c.id);
        m.a.free(c.code);
    }

    pub fn feed(m: *Machine, bytes: S) !void {
        var rest = bytes;
        while (rest.len != 0) {
            const end = mem.indexOfScalar(u8, rest, '\n');
            const part = rest[0 .. end orelse rest.len];
            if (m.over) |*s| {
                s.take(part);
            } else if (part.len > limit - m.line.items.len) {
                m.over = .{ .scanner = .initStreaming(m.a) };
                m.over.?.take(m.line.items);
                m.over.?.take(part);
                m.line.clearAndFree(m.a);
            } else try m.line.appendSlice(m.a, part);
            rest = rest[(end orelse break) + 1 ..];
            if (m.over) |*s| {
                try m.fail(
                    s.id(),
                    .request,
                    fmt.comptimePrint("the message is longer than {d} bytes and was not read", .{limit}),
                );
                s.scanner.deinit();
                m.over = null;
            } else {
                try m.message(m.line.items);
                m.line.clearRetainingCapacity();
            }
        }
    }

    /// The next cell to run, or null while one runs or none waits.
    pub fn next(m: *Machine) ?Call {
        if (m.running != null or m.waiting.items.len == 0) return null;
        m.running = m.waiting.orderedRemove(0);
        m.stopping = false;
        return m.running;
    }

    /// Answers the running call, unless the client took it back.
    pub fn finish(m: *Machine, text: S, failed: bool, did: []const Did, sample: ?Sample) !void {
        const c = m.running.?;
        defer m.drop(c);
        m.running = null;
        if (!m.stopping) try m.result(c.id, text, failed, did, sample);
    }

    fn message(m: *Machine, line: S) !void {
        const text = mem.trim(u8, line, " \t\r");
        if (text.len == 0) return;
        var arena: std.heap.ArenaAllocator = .init(m.a);
        defer arena.deinit();
        const a = arena.allocator();
        const value = json.parseFromSliceLeaky(Value, a, text, .{}) catch |err|
            return if (err == error.OutOfMemory) err else m.fail(null, .parse, "the line is not one JSON value");
        if (value != .object) {
            return m.fail(
                null,
                .request,
                if (value == .array)
                    "batches are not part of this protocol revision: send one message a line"
                else
                    "a message is a JSON object",
            );
        }
        const o = value.object;
        const id: ?S = if (o.get("id")) |v|
            try encoded(a, v) orelse return m.fail(null, .request, "an id is a string or an integer")
        else
            null;
        const method = if (o.get("method")) |v| string(v) else null;
        const version = if (o.get("jsonrpc")) |v| string(v) else null;
        // This server asks nothing, so an answer is to nobody.
        if (method == null and (o.contains("result") or o.contains("error"))) return;
        if (method == null or version == null or !mem.eql(u8, version.?, "2.0")) {
            return m.fail(id, .request, "a message has \"jsonrpc\": \"2.0\" and a \"method\"");
        }
        const params: json.ObjectMap = if (o.get("params")) |v|
            (if (v == .object) v.object else return if (id) |i| m.fail(i, .params, "\"params\" is an object"))
        else
            .empty;
        // A notification has no answer, also when nobody knows it.
        return if (id) |i|
            m.request(a, i, method.?, params)
        else if (mem.eql(u8, method.?, "notifications/cancelled"))
            m.cancel(a, params);
    }

    fn request(m: *Machine, a: A, id: S, name: S, params: json.ObjectMap) !void {
        const method = std.meta.stringToEnum(Method, name) orelse
            return m.fail(id, .method, try fmt.allocPrint(a, "there is no method {s}", .{name}));
        switch (method) {
            .initialize => {
                const asked = string(params.get("protocolVersion") orelse .null) orelse
                    return m.fail(id, .params, "\"protocolVersion\" is a string");
                m.ready = true;
                try m.reply(id, .{
                    .protocolVersion = for (revisions) |r| {
                        if (mem.eql(u8, r, asked)) break r;
                    } else revisions[0],
                    .capabilities = .{ .tools = struct {}{} },
                    .serverInfo = .{ .name = "blaze", .version = m.about.version },
                });
            },
            .ping => try m.reply(id, struct {}{}),
            .@"tools/list", .@"tools/call" => {
                if (!m.ready) {
                    return m.fail(
                        id,
                        .request,
                        "send initialize first: this server speaks MCP " ++
                            revisions[0] ++
                            " and keeps one session for each connection",
                    );
                }
                if (method == .@"tools/call") return m.call(a, id, params);
                try m.reply(id, .{ .tools = .{.{
                    .name = "blaze",
                    .description = m.about.description,
                    .inputSchema = .{
                        .type = "object",
                        .properties = .{ .code = .{ .type = "string", .description = "One cell of Blaze" } },
                        .required = .{"code"},
                        .additionalProperties = false,
                    },
                    .annotations = .{
                        .readOnlyHint = false,
                        .destructiveHint = m.about.writes,
                        .openWorldHint = m.about.net,
                    },
                }} });
            },
        }
    }

    fn call(m: *Machine, a: A, id: S, params: json.ObjectMap) !void {
        const name = string(params.get("name") orelse .null) orelse
            return m.fail(id, .params, "\"name\" is the name of a tool");
        if (!mem.eql(u8, name, "blaze")) {
            return m.fail(id, .params, try fmt.allocPrint(a, "there is no tool {s}: the only one is blaze", .{name}));
        }
        const given: json.ObjectMap = switch (params.get("arguments") orelse .null) {
            .object => |o| o,
            .null, .bool, .integer, .float, .number_string, .string, .array => .empty,
        };
        // The model wrote these, so it is the one to be told.
        const code = string(given.get("code") orelse .null) orelse
            return m.result(id, "the arguments are {\"code\": \"...\"}, where code is one cell", true, &.{}, null);
        if (given.count() != 1) {
            return m.result(
                id,
                "the only argument is code. Only the person who starts the server can give a cell more rights",
                true,
                &.{},
                null,
            );
        }
        if (m.running) |c| {
            if (mem.eql(u8, c.id, id)) return m.fail(id, .request, "a call with this id is not answered yet");
        }
        for (m.waiting.items) |c| {
            if (mem.eql(u8, c.id, id)) return m.fail(id, .request, "a call with this id is not answered yet");
        }
        if (m.waiting.items.len == queue) {
            return m.result(
                id,
                fmt.comptimePrint("{d} cells wait already. Cells of one session run one after the other", .{queue}),
                true,
                &.{},
                null,
            );
        }
        const own = try m.a.dupe(u8, id);
        errdefer m.a.free(own);
        const cell = try m.a.dupe(u8, code);
        errdefer m.a.free(cell);
        try m.waiting.append(m.a, .{ .id = own, .code = cell });
    }

    /// One that names nothing that runs or waits came too late.
    fn cancel(m: *Machine, a: A, params: json.ObjectMap) !void {
        const id = try encoded(a, params.get("requestId") orelse return) orelse return;
        if (m.running) |c| {
            if (mem.eql(u8, c.id, id)) {
                m.stopping = true;
            }
        }
        for (m.waiting.items, 0..) |c, i| if (mem.eql(u8, c.id, id)) return m.drop(m.waiting.orderedRemove(i));
    }

    fn result(m: *Machine, id: S, text: S, failed: bool, did: []const Did, sample: ?Sample) !void {
        const content = .{.{ .type = "text", .text = text }};
        const edits = @import("render.zig").Edits{ .items = did };
        if (sample) |value| {
            try m.reply(id, .{
                .content = content,
                .isError = failed,
                .structuredContent = .{ .did = edits, .sample = @import("render.zig").JsonSample{ .data = value } },
            });
        } else {
            try m.reply(id, .{ .content = content, .isError = failed, .structuredContent = .{ .did = edits } });
        }
    }

    fn reply(m: *Machine, id: S, value: anytype) !void {
        try m.out.writer.print("{{\"jsonrpc\":\"2.0\",\"id\":{s},\"result\":{f}}}\n", .{ id, json.fmt(value, .{}) });
    }

    /// Without an id that could be read the answer has none: the schema knows no null.
    fn fail(m: *Machine, id: ?S, code: Code, text: S) !void {
        const w = &m.out.writer;
        try w.writeAll("{\"jsonrpc\":\"2.0\",");
        if (id) |i| try w.print("\"id\":{s},", .{i});
        try w.print("\"error\":{f}}}\n", .{json.fmt(.{ .code = @backingInt(code), .message = text }, .{})});
    }
};

fn string(v: Value) ?S {
    return switch (v) {
        .string => |s| s,
        .null, .bool, .integer, .float, .number_string, .array, .object => null,
    };
}

/// An id as JSON, which is how it is kept, compared and sent back. Null when it is none.
fn encoded(a: A, v: Value) A.Error!?S {
    return switch (v) {
        .integer => |n| try fmt.allocPrint(a, "{d}", .{n}),
        .string => |s| try fmt.allocPrint(a, "{f}", .{json.fmt(s, .{})}),
        .null, .bool, .float, .number_string, .array, .object => null,
    };
}

/// Finds the id of a message that is too long to keep, so that the client learns which request failed. Many send it
/// last.
const Seek = struct {
    scanner: json.Scanner,
    over: bool = false,
    /// The next token of the outermost object is a key.
    key: bool = false,
    named: bool = false,
    text: [128]u8 = undefined,
    len: usize = 0,
    /// The token does not fit in `text`.
    long: bool = false,
    found: ?enum { number, string } = null,

    fn take(s: *Seek, bytes: S) void {
        if (s.over or bytes.len == 0) return;
        s.scanner.feedInput(bytes);
        while (true) {
            const token = s.scanner.next() catch |err| {
                s.over = err != error.BufferUnderrun;
                return;
            };
            if (s.scanner.stackHeight() != 1) continue;
            switch (token) {
                .partial_string, .partial_number => |part| s.keep(part),
                .partial_string_escaped_1,
                .partial_string_escaped_2,
                .partial_string_escaped_3,
                .partial_string_escaped_4,
                => s.long = true,
                .object_begin => s.key = true,
                .string, .number => |part| {
                    s.keep(part);
                    if (s.key) {
                        s.named = !s.long and mem.eql(u8, s.text[0..s.len], "id");
                    } else if (s.named) {
                        if (!s.long) s.found = if (token == .number) .number else .string;
                        s.over = true;
                        return;
                    }
                    s.next();
                },
                .array_end, .object_end, .true, .false, .null => s.next(),
                // Only the outermost one leaves the height at 1.
                .array_begin => {
                    s.over = true;
                    return;
                },
                .allocated_number, .allocated_string, .end_of_document => {},
            }
        }
    }

    fn keep(s: *Seek, part: S) void {
        s.long = s.long or part.len > s.text.len - s.len;
        if (s.long) return;
        @memcpy(s.text[s.len..][0..part.len], part);
        s.len += part.len;
    }

    fn next(s: *Seek) void {
        s.key = !s.key;
        s.len = 0;
        s.long = false;
    }

    /// As JSON. It borrows `text`.
    fn id(s: *Seek) ?S {
        switch (s.found orelse return null) {
            .number => {
                _ = fmt.parseInt(i64, s.text[0..s.len], 10) catch return null;
                return s.text[0..s.len];
            },
            .string => {
                if (s.len + 2 > s.text.len) return null;
                mem.copyBackwards(u8, s.text[1..][0..s.len], s.text[0..s.len]);
                s.text[0] = '"';
                s.text[s.len + 1] = '"';
                return s.text[0 .. s.len + 2];
            },
        }
    }
};

const t = std.testing;

const Talk = struct {
    m: Machine,

    fn init(ready: bool) !Talk {
        var talk: Talk = .{ .m = .init(t.allocator, .{ .version = "1", .description = "d" }) };
        if (ready) {
            errdefer talk.m.deinit();
            try talk.m.feed(
                "{\"jsonrpc\":\"2.0\",\"id\":0,\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-11-25\"}}\n{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}\n",
            );
            talk.m.out.clearRetainingCapacity();
        }
        return talk;
    }

    fn says(talk: *Talk, want: S, line: S) !void {
        try talk.m.feed(line);
        try talk.m.feed("\n");
        try talk.said(want);
    }

    fn said(talk: *Talk, want: S) !void {
        defer talk.m.out.clearRetainingCapacity();
        try t.expectEqualStrings(want, talk.m.out.written());
    }
};

test "mcp agrees on a revision: the client's when it is known, else the newest" {
    for ([_][2]S{
        .{ "2025-06-18", "2025-06-18" }, .{ "2024-11-05", "2024-11-05" }, .{ "2026-07-28", "2025-11-25" },
        .{ "2025-03-26", "2025-11-25" }, .{ "x", "2025-11-25" },
    }) |pair| {
        var talk = try Talk.init(false);
        defer talk.m.deinit();
        var buf: [512]u8 = undefined;
        var buf2: [512]u8 = undefined;
        try talk.says(
            try fmt.bufPrint(
                &buf,
                "{{\"jsonrpc\":\"2.0\",\"id\":\"a\",\"result\":{{\"protocolVersion\":\"{s}\",\"capabilities\":{{\"tools\":{{}}}},\"serverInfo\":{{\"name\":\"blaze\",\"version\":\"1\"}}}}}}\n",
                .{pair[1]},
            ),
            try fmt.bufPrint(
                &buf2,
                "{{\"jsonrpc\":\"2.0\",\"id\":\"a\",\"method\":\"initialize\",\"params\":{{\"protocolVersion\":\"{s}\",\"capabilities\":{{}}}}}}",
                .{pair[0]},
            ),
        );
    }
}

test "mcp sends a client of both kinds back to initialize" {
    var talk = try Talk.init(false);
    defer talk.m.deinit();
    try talk.says(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"error\":{\"code\":-32601,\"message\":\"there is no method server/discover\"}}\n",
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"server/discover\",\"params\":{\"_meta\":{\"io.modelcontextprotocol/protocolVersion\":\"2026-07-28\"}}}",
    );
    try talk.m.feed(
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"tools/call\",\"params\":{\"name\":\"blaze\",\"arguments\":{\"code\":\"1\"}}}\n",
    );
    try t.expect(mem.find(u8, talk.m.out.written(), "\"code\":-32600,\"message\":\"send initialize first") != null);
    try t.expectEqual(null, talk.m.next());
}

test "mcp answers what is wrong with a message by its code" {
    var talk = try Talk.init(true);
    defer talk.m.deinit();
    for ([_]struct { S, ?S, i32 }{
        .{ "{", null, -32700 },
        .{ "[{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\"}]", null, -32600 },
        .{ "7", null, -32600 },
        .{ "{\"jsonrpc\":\"2.0\",\"id\":null,\"method\":\"ping\"}", null, -32600 },
        .{ "{\"jsonrpc\":\"2.0\",\"id\":1.5,\"method\":\"ping\"}", null, -32600 },
        .{ "{\"jsonrpc\":\"1.0\",\"id\":1,\"method\":\"ping\"}", "1", -32600 },
        .{ "{\"jsonrpc\":\"2.0\",\"id\":1}", "1", -32600 },
        .{ "{\"jsonrpc\":\"2.0\",\"id\":\"q\\\"\",\"method\":\"resources/list\"}", "\"q\\\"\"", -32601 },
        .{ "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\",\"params\":[]}", "1", -32602 },
        .{ "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\"}", "1", -32602 },
        .{ "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"bash\"}}", "1", -32602 },
    }) |case| {
        try talk.m.feed(case[0]);
        try talk.m.feed("\r\n");
        const got = try json.parseFromSlice(Value, t.allocator, talk.m.out.written(), .{});
        defer got.deinit();
        try t.expectEqual(case[2], got.value.object.get("error").?.object.get("code").?.integer);
        if (case[1]) |id| {
            var buf: [64]u8 = undefined;
            try t.expect(mem.find(u8, talk.m.out.written(), try fmt.bufPrint(&buf, "\"id\":{s},", .{id})) != null);
        } else try t.expectEqual(null, got.value.object.get("id"));
        talk.m.out.clearRetainingCapacity();
    }
    // None of these has an answer.
    try talk.says(
        "",
        "\n  \n{\"jsonrpc\":\"2.0\",\"method\":\"notifications/other\"}\n{\"jsonrpc\":\"2.0\",\"method\":\"ping\"}\n{\"jsonrpc\":\"2.0\",\"id\":4,\"result\":{}}",
    );
}

test "mcp runs calls in order and one at a time, wherever the bytes are cut" {
    const text =
        \\{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"blaze","arguments":{"code":"let é = 1"}}}
        \\{"jsonrpc":"2.0","id":2,"method":"ping"}
        \\{"jsonrpc":"2.0","id":"three","method":"tools/call","params":{"name":"blaze","arguments":{"code":"é"}}}
        \\
    ;
    for ([_]usize{ 1, 7, text.len }) |step| {
        var talk = try Talk.init(true);
        defer talk.m.deinit();
        var i: usize = 0;
        while (i < text.len) : (i += step) try talk.m.feed(text[i..@min(text.len, i + step)]);
        try talk.said("{\"jsonrpc\":\"2.0\",\"id\":2,\"result\":{}}\n");
        try t.expectEqualStrings("let é = 1", talk.m.next().?.code);
        try t.expectEqual(null, talk.m.next());
        try talk.m.finish("a\n\"b\"", false, &.{.{ .name = "question", .edit = "add ?" }}, null);
        try talk.said(
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{\"content\":[{\"type\":\"text\",\"text\":\"a\\n\\\"b\\\"\"}],\"isError\":false,\"structuredContent\":{\"did\":[{\"name\":\"question\",\"edit\":\"add ?\"}]}}}\n",
        );
        try t.expectEqualStrings("é", talk.m.next().?.code);
        try talk.m.finish("no", true, &.{}, null);
        try talk.said(
            "{\"jsonrpc\":\"2.0\",\"id\":\"three\",\"result\":{\"content\":[{\"type\":\"text\",\"text\":\"no\"}],\"isError\":true,\"structuredContent\":{\"did\":[]}}}\n",
        );
    }
}

test "mcp tells the model of wrong arguments and the client of a second use of an id" {
    var talk = try Talk.init(true);
    defer talk.m.deinit();
    for ([_]S{ "{}", "{\"code\":1}", "{\"code\":\"1\",\"grant\":\"net\"}", "[]" }) |args| {
        var buf: [256]u8 = undefined;
        try talk.m.feed(try fmt.bufPrint(
            &buf,
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{{\"name\":\"blaze\",\"arguments\":{s}}}}}\n",
            .{args},
        ));
        try t.expect(mem.find(u8, talk.m.out.written(), "\"isError\":true") != null);
        talk.m.out.clearRetainingCapacity();
        try t.expectEqual(null, talk.m.next());
    }
    const call =
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"blaze\",\"arguments\":{\"code\":\"1\"}}}\n";
    try talk.m.feed(call);
    try talk.m.feed(call);
    try t.expect(mem.find(u8, talk.m.out.written(), "-32600") != null);
    _ = talk.m.next();
    talk.m.out.clearRetainingCapacity();
    try talk.m.feed(call);
    try t.expect(mem.find(u8, talk.m.out.written(), "-32600") != null);
}

test "mcp a call that is taken back gets no answer, whether it runs or waits" {
    var talk = try Talk.init(true);
    defer talk.m.deinit();
    for ([_]S{ "1", "2", "3" }) |id| {
        var buf: [256]u8 = undefined;
        try talk.m.feed(try fmt.bufPrint(
            &buf,
            "{{\"jsonrpc\":\"2.0\",\"id\":{s},\"method\":\"tools/call\",\"params\":{{\"name\":\"blaze\",\"arguments\":{{\"code\":\"{s}\"}}}}}}\n",
            .{ id, id },
        ));
    }
    try t.expectEqualStrings("1", talk.m.next().?.code);
    for ([_]S{ "\"1\"", "9", "2" }) |id| {
        var buf: [256]u8 = undefined;
        try talk.m.feed(try fmt.bufPrint(
            &buf,
            "{{\"jsonrpc\":\"2.0\",\"method\":\"notifications/cancelled\",\"params\":{{\"requestId\":{s}}}}}\n",
            .{id},
        ));
        try t.expect(!talk.m.stopping);
    }
    try talk.m.feed("{\"jsonrpc\":\"2.0\",\"method\":\"notifications/cancelled\",\"params\":{\"requestId\":1}}\n");
    try t.expect(talk.m.stopping);
    try talk.m.finish("late", false, &.{}, null);
    try talk.said("");
    try t.expectEqualStrings("3", talk.m.next().?.code);
    try t.expect(!talk.m.stopping);
}

test "mcp a message over the limit is refused by its id and the next one is read" {
    const long = try t.allocator.alloc(u8, limit);
    defer t.allocator.free(long);
    @memset(long, 'x');
    for ([_]struct { S, S, S }{
        .{ "{\"method\":\"m\",\"params\":{\"id\":5,\"code\":\"", "\"},\"jsonrpc\":\"2.0\",\"id\":17}", "\"id\":17," },
        .{ "{\"id\":\"a-1\",\"params\":\"", "\"}", "\"id\":\"a-1\"," },
        .{ "{\"\\u0069d\":3,\"x\":[{\"id\":4}],\"params\":\"", "\"}", "" },
        .{ "", "", "" },
    }) |case| {
        for ([_]usize{ 1000, limit }) |step| {
            var talk = try Talk.init(true);
            defer talk.m.deinit();
            try talk.m.feed(case[0]);
            var i: usize = 0;
            while (i < long.len) : (i += step) try talk.m.feed(long[i..@min(long.len, i + step)]);
            try talk.m.feed("x");
            for (case[1]) |byte| try talk.m.feed(&.{byte});
            try t.expect(talk.m.line.capacity == 0);
            var buf: [256]u8 = undefined;
            try talk.says(
                try fmt.bufPrint(
                    &buf,
                    "{{\"jsonrpc\":\"2.0\",{s}\"error\":{{\"code\":-32600,\"message\":\"the message is longer than 4194304 bytes and was not read\"}}}}\n",
                    .{case[2]},
                ),
                "",
            );
            try talk.says(
                "{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{}}\n",
                "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\"}",
            );
        }
    }
}
