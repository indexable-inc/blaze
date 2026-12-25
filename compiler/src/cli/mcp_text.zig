//! What a model reads of `blaze mcp`: the tool's description, a cell's output cut to size, and the server settings.
const std = @import("std");
const A = std.mem.Allocator;
const S = []const u8;
const fmt = std.fmt;
const mem = std.mem;
const unicode = std.unicode;

/// The only documentation that a model gets. `zig build test-mcp` runs each line of the examples.
pub const description =
    \\Run one Blaze cell (Rust with checked arithmetic) to compute, query files or inspect the project. Returns text and structuredContent.sample.
    \\
    \\An expression prints its value. Live sessions keep bindings and mutations. Use rN for a stored result of cell N, counting all submissions and undo() to restore one of the last eight states. A replay notice means only items and literal bindings persist. Examples, one cell each:
    \\
    \\
++ examples ++
    \\
    \\
    \\Leave out `use` and `?`. Blaze checks edits and reports them in `did:`. Enter `behavior` for settings. If asked, send `yes` for one choice or its letter as the next cell.
    \\
    \\Unlike Rust: + - * never wrap; a result that does not fit stops the cell with a panic, in every build. Methods take `self`, `mut self` or `move self`, never `&self`. A parameter only looks at its argument unless marked: fn f(mut a: A, move b: B), called f(mut a, move b).
    \\
    \\Project, one direct call each: project.packages() lists name and path, project.check() lists errors, project.build(), project.test("name") runs tests whose name has that text, project.sig("module::item") shows a signature. Narrow rows with .where(.code == "E0507"), .sort(.line), .take(20). ls(dir) and walk(dir) have name, path, size, is_dir.
    \\
    \\Cells read the working directory, write nothing, have no network or environment variables and start no program. Only the person starting Blaze can add grants.
;

pub const examples =
    \\fn double(x: i32) -> Option<i32> { x.checked_mul(2) }
    \\double(21)
    \\walk("src").where(.name.ends_with(".rs")).sort(-.size).take(5).run()?
    \\std::fs::read_to_string("project.bl").lines().filter(|l| l.contains("name")).count()
;

/// The description, and how this server was started.
pub fn describe(a: A, limit: u32, grants: []const S) !S {
    const base = try fmt.allocPrint(a, "{s} A cell is stopped after {d} s.", .{ description, limit });
    if (grants.len == 0) return base;
    return fmt.allocPrint(a, "{s}\n\nThis server was also given: {s}.", .{ base, try mem.join(a, ", ", grants) });
}

/// Keeps the start and the end of an output of any length. The bytes may come in any pieces.
pub const Clip = struct {
    pub const head_size = 24 << 10;
    pub const tail_size = 8 << 10;

    head: [head_size]u8 = undefined,
    tail: [tail_size]u8 = undefined,
    len: u64 = 0,
    rows: u64 = 0,

    pub fn add(c: *Clip, bytes: S) void {
        c.rows += mem.countScalar(u8, bytes, '\n');
        var rest = bytes;
        if (c.len < head_size) {
            const n: usize = @min(rest.len, head_size - @as(usize, @intCast(c.len)));
            @memcpy(c.head[@intCast(c.len)..][0..n], rest[0..n]);
            c.len += n;
            rest = rest[n..];
        }
        // What the next bytes would push out need not go in.
        const skipped = rest.len -| tail_size;
        c.len += skipped;
        for (rest[skipped..]) |byte| {
            c.tail[@intCast((c.len - head_size) % tail_size)] = byte;
            c.len += 1;
        }
    }

    /// Whole when it fits, else without the rows in the middle. Bytes that are no UTF-8 are replaced, as JSON has none.
    pub fn text(c: *const Clip, a: A) !S {
        const head = c.head[0..@intCast(@min(c.len, head_size))];
        const beyond = c.len - head.len;
        var tail: std.ArrayList(u8) = .empty;
        const kept: usize = @intCast(@min(beyond, tail_size));
        for (0..kept) |i| try tail.append(a, c.tail[@intCast((beyond - kept + i) % tail_size)]);
        if (beyond <= tail_size) {
            return fmt.allocPrint(a, "{f}", .{unicode.fmtUtf8(try mem.concat(a, u8, &.{ head, tail.items }))});
        }
        // Whole rows, unless one is longer than all that is kept.
        const start = head[0 .. (mem.lastIndexOfScalar(u8, head, '\n') orelse head.len - 1) + 1];
        const end = tail.items[if (mem.indexOfScalar(u8, tail.items, '\n')) |at| at + 1 else 0..];
        const rows = c.rows - mem.countScalar(u8, start, '\n') - mem.countScalar(u8, end, '\n');
        return fmt.allocPrint(
            a,
            "{f}{s}[{d} rows, {d} bytes left out here. Ask for less, as with .where(...) or .take(20)]\n{f}",
            .{
                unicode.fmtUtf8(start),
                if (mem.endsWith(u8, start, "\n")) "" else "\n",
                rows,
                c.len - start.len - end.len,
                unicode.fmtUtf8(end),
            },
        );
    }
};

const t = std.testing;

test "mcp description is short" {
    var words: usize = 0;
    var each = mem.tokenizeAny(u8, description, " \n");
    while (each.next()) |_| words += 1;
    try t.expect(words <= 250);
}

test "mcp output that fits is whole, and a longer one loses whole rows from its middle" {
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var all: std.Io.Writer.Allocating = .init(a);
    for (0..10_000) |i| try all.writer.print("row {d}\n", .{i});
    const text = all.written();
    for ([_]usize{ 0, 5, Clip.head_size, Clip.head_size + 1, Clip.head_size + Clip.tail_size }) |n| {
        var c: Clip = .{};
        c.add(text[0..n]);
        try t.expectEqualStrings(text[0..n], try c.text(a));
    }
    var whole: ?S = null;
    for ([_]usize{ 1, 13, 5000, text.len }) |step| {
        var c: Clip = .{};
        var i: usize = 0;
        while (i < text.len) : (i += step) c.add(text[i..@min(text.len, i + step)]);
        const got = try c.text(a);
        if (whole) |w| try t.expectEqualStrings(w, got);
        whole = got;
    }
    var rows: usize = 0;
    var bytes: usize = 0;
    var left: [2]usize = undefined;
    var lines = mem.splitScalar(u8, mem.trimEnd(u8, whole.?, "\n"), '\n');
    while (lines.next()) |line| {
        if (mem.cutPrefix(u8, line, "[")) |note| {
            var numbers = mem.tokenizeAny(u8, note, " ,");
            left[0] = try fmt.parseInt(usize, numbers.next().?, 10);
            _ = numbers.next();
            left[1] = try fmt.parseInt(usize, numbers.next().?, 10);
            continue;
        }
        try t.expect(mem.startsWith(u8, line, "row "));
        rows += 1;
        bytes += line.len + 1;
    }
    try t.expectEqual(10_000, rows + left[0]);
    try t.expectEqual(text.len, bytes + left[1]);
}

test "mcp output is UTF-8 and one endless row is cut too" {
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var c: Clip = .{};
    c.add("a\xffb");
    try t.expectEqualStrings("a\u{fffd}b", try c.text(a));
    c = .{};
    for (0..40_000) |_| c.add("é");
    const got = try c.text(a);
    try t.expect(unicode.utf8ValidateSlice(got));
    try t.expect(mem.find(u8, got, "\n[0 rows, 47232 bytes left out") != null);
}
