//! Read one balanced cell. Restore cooked input before compiling or running it.
const std = @import("std");
const lexer = @import("../rust/syntax/lexer.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const heap = std.heap;
const mem = std.mem;
const posix = std.posix;
const limit = 1 << 20;

pub const Input = struct {
    io: Io,
    reader: Io.File.Reader,
    history: ?History,

    pub fn init(io: Io, a: A) !Input {
        const file = Io.File.stdin();
        const tty = try file.isTty(io);
        return .{
            .io = io,
            .reader = file.readerStreaming(io, try a.alloc(u8, if (tty) 1 else 4096)),
            .history = if (tty) .{ .a = a } else null,
        };
    }

    pub fn next(self: *Input, a: A) !?S {
        const r = &self.reader.interface;
        const history = if (self.history) |*h| h else return readCell(a, r, null);
        if (@import("builtin").os.tag == .windows) return error.GapWindowsReplTerminal;
        const fd = Io.File.stdin().handle;
        const old = try posix.tcgetattr(fd);
        var mode = old;
        mode.lflag.ICANON = false;
        mode.lflag.ECHO = false;
        mode.lflag.ISIG = false;
        mode.iflag.IXON = false;
        mode.cc[@backingInt(posix.V.MIN)] = 1;
        mode.cc[@backingInt(posix.V.TIME)] = 0;
        var buf: [4096]u8 = undefined;
        var out = Io.File.stderr().writerStreaming(self.io, &buf);
        try posix.tcsetattr(fd, .NOW, mode);
        const result = readCell(a, r, .{ .history = history, .w = &out.interface, .io = self.io });
        try posix.tcsetattr(fd, .NOW, old);
        return result;
    }
};

const History = struct {
    a: A,
    lines: ArrayList(S) = .empty,
};

const Terminal = struct {
    history: *History,
    io: Io,
    w: *Io.Writer,

    fn complete(t: Terminal, a: A, line: *ArrayList(u8), room: usize) !void {
        const prefix = line.items;
        var scratch = heap.ArenaAllocator.init(heap.page_allocator);
        defer scratch.deinit();
        const temp = scratch.allocator();
        var matches: ArrayList(S) = .empty;
        if (mem.find(u8, prefix, "::") == null) {
            for (try @import("command_index.zig").members(temp, t.io)) |member| {
                const name = try @import("../rust/package/units.zig").normalized(temp, member.short);
                if (mem.startsWith(u8, name, prefix)) try matches.append(temp, name);
            }
        } else {
            var rows: @import("../project/rows.zig").Rows = .{ .a = temp };
            var log: Io.Writer.Allocating = .init(temp);
            if (try @import("call.zig").collect(temp, t.io, &log.writer, &rows, prefix) != 0) {
                return error.ProjectCommandFailed;
            }
            for (rows.items.items) |row| {
                if (mem.startsWith(u8, row.crate, prefix)) {
                    try matches.append(temp, row.crate);
                }
            }
        }
        if (matches.items.len == 1) {
            const name = matches.items[0];
            if (name.len > room) return error.ReplCellTooLong;
            try line.appendSlice(a, name[prefix.len..]);
        } else {
            try t.w.writeByte('\n');
            for (matches.items[0..@min(matches.items.len, 32)]) |name| try t.w.print("{s}\n", .{name});
            if (matches.items.len > 32) try t.w.writeAll("Type more of the name to narrow the list.\n");
        }
    }

    fn draw(t: Terminal, prompt: S, bytes: S, cursor: usize) !void {
        try t.w.writeAll("\r");
        try t.w.writeAll(prompt);
        try t.w.writeAll(bytes);
        try t.w.writeAll("\x1b[K");
        if (cursor != bytes.len) {
            try t.w.writeAll("\r");
            try t.w.writeAll(prompt);
            try t.w.writeAll(bytes[0..cursor]);
        }
        try t.w.flush();
    }

    fn finish(t: Terminal) !void {
        try t.w.writeAll("\n");
        try t.w.flush();
    }
};

fn previous(bytes: S, i: usize) usize {
    var p = i -| 1;
    while (p > 0 and bytes[p] & 0xc0 == 0x80) p -= 1;
    return p;
}

fn following(bytes: S, i: usize) usize {
    if (i == bytes.len) return i;
    var p = i + 1;
    while (p < bytes.len and bytes[p] & 0xc0 == 0x80) p += 1;
    return p;
}

fn readCell(a: A, r: *Io.Reader, term: ?Terminal) !?S {
    var cell: ArrayList(u8) = .empty;
    var line: ArrayList(u8) = .empty;
    while (true) {
        line.clearRetainingCapacity();
        const prompt = if (cell.items.len == 0) "blaze> " else "  ...> ";
        var cursor: usize = 0;
        const history = if (term) |t| t.history.lines.items else &.{};
        var index = history.len;
        var draft: S = "";
        var redraw = true;
        while (true) {
            if (term) |t| {
                if (redraw) try t.draw(prompt, line.items, cursor);
                redraw = true;
            }
            const ch = r.takeByte() catch |err| {
                if (err != error.EndOfStream) return err;
                if (cell.items.len + line.items.len == 0) return null;
                try cell.appendSlice(a, line.items);
                return cell.items;
            };
            if (ch == '\n' or (ch == '\r' and term != null)) break;
            if (term) |t| switch (ch) {
                3 => {
                    cell.clearRetainingCapacity();
                    line.clearRetainingCapacity();
                    break;
                },
                4 => {
                    try t.finish();
                    return null;
                },
                9 => if (cursor == line.items.len and
                    cursor != 0 and
                    cell.items.len == 0 and
                    mem.findAny(u8, line.items, " \t(") == null)
                {
                    t.complete(a, &line, limit) catch |e| try t.w.print("\nCompletion failed ({t})\n", .{e});
                    cursor = line.items.len;
                    continue;
                },
                8, 127 => {
                    const start = previous(line.items, cursor);
                    line.replaceRangeAssumeCapacity(start, cursor - start, "");
                    cursor = start;
                    continue;
                },
                27 => {
                    if (try r.takeByte() != '[') continue;
                    switch (try r.takeByte()) {
                        'A', 'B' => |key| {
                            if (index == history.len) draft = try a.dupe(u8, line.items);
                            index = if (key == 'A') index -| 1 else @min(index + 1, history.len);
                            const entry = if (index == history.len) draft else history[index];
                            if (entry.len > limit - cell.items.len) return error.ReplCellTooLong;
                            line.clearRetainingCapacity();
                            try line.appendSlice(a, entry);
                            cursor = line.items.len;
                        },
                        'C' => cursor = following(line.items, cursor),
                        'D' => cursor = previous(line.items, cursor),
                        else => {},
                    }
                    continue;
                },
                else => if (ch < 32 and ch != '\t') continue,
            };
            var encoded: [4]u8 = undefined;
            encoded[0] = ch;
            const len = if (term != null) try std.unicode.utf8ByteSequenceLength(ch) else 1;
            if (len > limit - cell.items.len - line.items.len) return error.ReplCellTooLong;
            if (len > 1) {
                try r.readSliceAll(encoded[1..len]);
                if (!std.unicode.utf8ValidateSlice(encoded[0..len])) return error.InvalidReplUtf8;
            }
            try line.insertSlice(a, cursor, encoded[0..len]);
            cursor += len;
            if (term) |t| {
                if (cursor == line.items.len) {
                    try t.w.writeAll(encoded[0..len]);
                    try t.w.flush();
                    redraw = false;
                }
            }
        }
        if (term) |t| {
            try t.finish();
            if (line.items.len != 0) try t.history.lines.append(t.history.a, try t.history.a.dupe(u8, line.items));
        }
        const can_finish = cell.items.len == 0 or mem.findAny(u8, line.items, ")]}") != null;
        try cell.appendSlice(a, line.items);
        if (can_finish and !try incomplete(a, cell.items)) return cell.items;
        if (cell.items.len == limit) return error.ReplCellTooLong;
        try cell.append(a, '\n');
    }
}

// Let the compiler diagnose mismatched delimiters. Ignore comments and strings.
fn incomplete(a: A, bytes: S) !bool {
    var result = try lexer.lex(a, bytes);
    defer result.deinit(a);
    var stack: ArrayList(lexer.TokenTag) = .empty;
    defer stack.deinit(a);
    for (result.tokens.items(.tag)) |tag| {
        if (tag == .l_paren) try stack.append(a, .r_paren);
        if (tag == .l_brace) try stack.append(a, .r_brace);
        if (tag == .l_bracket) try stack.append(a, .r_bracket);
        if (tag == .r_paren or tag == .r_brace or tag == .r_bracket) {
            if ((stack.pop() orelse return false) != tag) return false;
        }
    }
    return stack.items.len != 0;
}

test "repl plain input groups Rust delimiters and submits a final partial line" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var r = Io.Reader.fixed("{ // }\n r#\"(\"#\n}\n(]\n42");
    try t.expectEqualStrings("{ // }\n r#\"(\"#\n}", (try readCell(a, &r, null)).?);
    try t.expectEqualStrings("(]", (try readCell(a, &r, null)).?);
    try t.expectEqualStrings("42", (try readCell(a, &r, null)).?);
    try t.expect(try readCell(a, &r, null) == null);
}

test "repl editor recalls a line, edits UTF-8 and restores a draft" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var history = History{ .a = a };
    var buf: [1024]u8 = undefined;
    var w = Io.Writer.fixed(&buf);
    const term = Terminal{ .history = &history, .w = &w, .io = std.testing.io };
    var r = Io.Reader.fixed("é2\r\x1b[A\x1b[D\x7f4\r9\x1b[A\x1b[B\r\x04");
    try t.expectEqualStrings("é2", (try readCell(a, &r, term)).?);
    try t.expectEqualStrings("42", (try readCell(a, &r, term)).?);
    try t.expectEqualStrings("9", (try readCell(a, &r, term)).?);
    try t.expect(try readCell(a, &r, term) == null);
}
