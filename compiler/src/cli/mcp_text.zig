//! What a model reads of `blaze mcp`: the tool's description, a cell's output cut to size, and which grant is missing.
const std = @import("std");
const lexer = @import("../rust/syntax/lexer.zig");
const A = std.mem.Allocator;
const S = []const u8;

/// The only documentation that a model gets. `zig build test-mcp` runs each line of the examples.
pub const description =
    \\Run one cell of Blaze, a Rust with checked arithmetic. Returns what it prints, or the compiler's errors. Use it instead of a shell or Python to compute, query files and ask about the project in the working directory.
    \\
    \\A cell is one expression, whose value is printed, or one declaration: fn, struct, enum, trait, impl, type, const, use, or `let` with a literal. Several statements go in a block: { let v = f(); v.len() }. Examples, one cell each:
    \\
    \\
++ examples ++
    \\
    \\
    \\Declarations stay for later calls; computed values do not. A failed cell changes nothing.
    \\
    \\Unlike Rust: + - * never wrap; a result that does not fit stops the cell with a panic, in every build. Methods take `self`, `mut self` or `move self`, never `&self`. A parameter only looks at its argument unless marked: fn f(mut a: A, move b: B), called f(mut a, move b).
    \\
    \\Project, one direct call each: project.check() has a row for each error, project.build(), project.test("name") runs tests whose name has that text, project.sig("module::item") shows a signature. Narrow rows with .where(.code == "E0507"), .sort(.line), .take(20). ls(dir) and walk(dir) have name, path, size, is_dir.
    \\
    \\A cell reads the working directory, writes nothing, has no network or environment variables and starts no program. If one needs more, the result names the grant that the person can add; no cell can.
;

pub const examples =
    \\fn double(x: i32) -> Option<i32> { x.checked_mul(2) }
    \\double(21)
    \\walk("src").where(.name.ends_with(".rs")).sort(-.size).take(5)
    \\std::fs::read_to_string("Cargo.toml")?.lines().filter(|l| l.contains("version")).count()
;

/// The description, and how this server was started.
pub fn describe(a: A, limit: u32, grants: []const S) !S {
    const base = try std.fmt.allocPrint(a, "{s} A cell is stopped after {d} s.", .{ description, limit });
    if (grants.len == 0) return base;
    return std.fmt.allocPrint(a, "{s}\n\nThis server was also given: {s}.", .{ base, try std.mem.join(a, ", ", grants) });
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
        c.rows += std.mem.countScalar(u8, bytes, '\n');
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
        if (beyond <= tail_size) return std.fmt.allocPrint(a, "{f}", .{std.unicode.fmtUtf8(try std.mem.concat(a, u8, &.{ head, tail.items }))});
        // Whole rows, unless one is longer than all that is kept.
        const start = head[0 .. (std.mem.lastIndexOfScalar(u8, head, '\n') orelse head.len - 1) + 1];
        const end = tail.items[if (std.mem.indexOfScalar(u8, tail.items, '\n')) |at| at + 1 else 0..];
        const rows = c.rows - std.mem.countScalar(u8, start, '\n') - std.mem.countScalar(u8, end, '\n');
        return std.fmt.allocPrint(a, "{f}{s}[{d} rows, {d} bytes left out here. Ask for less, as with .where(...) or .take(20)]\n{f}", .{
            std.unicode.fmtUtf8(start), if (std.mem.endsWith(u8, start, "\n")) "" else "\n", rows, c.len - start.len - end.len, std.unicode.fmtUtf8(end),
        });
    }
};

/// The words that std prints for a refusal of the system, by `{}` and by `{:?}`.
const refusals = [_]S{ "PermissionDenied", "(os error 1)", "(os error 13)", "failed to lookup address" };
const changes = [_]S{ "write", "create", "remove", "rename", "append", "set_len" };
const sockets = [_]S{ "std::net", "TcpStream", "TcpListener", "UdpSocket", "ToSocketAddrs" };

/// What to grant when `output` has a refusal, or null. The system does not say what it refused, so this goes by the
/// paths that the cell names and says so by "if". `cwd` is canonical.
pub fn advice(a: A, code: S, output: S, cwd: S, net: bool) !?S {
    if (!contains(output, &refusals)) return null;
    var out: std.Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    try w.writeAll("\nIf the confinement refused this: only the person who starts the server can allow it, with\n");
    if (std.mem.find(u8, code, "Command") != null) return "\nA cell starts no program, and no grant changes that.\n";
    if (contains(code, &sockets)) {
        if (net) return null;
        try w.writeAll("  blaze mcp --grant net\n");
        return out.written();
    }
    const writes = contains(code, &changes);
    var lexed = try lexer.lex(a, code);
    defer lexed.deinit(a);
    var inside: ?S = null;
    var outside: std.array_hash_map.String(void) = .empty;
    for (lexed.tokens.items(.tag), 0..) |tag, i| {
        if (tag != .str_lit and tag != .raw_str_lit) continue;
        const word = lexer.unescapeStringLit(a, lexed.slice(code, i), tag) catch continue;
        if (word.len == 0 or std.mem.findAny(u8, word, "\n\x00") != null) continue;
        const path = try std.fs.path.resolvePosix(a, &.{ cwd, word });
        const own = std.mem.startsWith(u8, path, cwd) and (path.len == cwd.len or path[cwd.len] == '/');
        // Any text can be a name in the working directory. There only a change can be refused.
        if (own) inside = inside orelse path else try outside.put(a, path, {});
    }
    // A file that is not there yet cannot be granted, so its folder is.
    if (outside.count() != 0) {
        for (outside.keys()) |path| if (writes) try w.print("  blaze mcp --grant 'fs=rw:{s}'\n", .{std.fs.path.dirnamePosix(path) orelse "/"}) else try w.print("  blaze mcp --grant 'fs=ro:{s}'\n", .{path});
    } else if (writes and inside != null) {
        try w.print("  blaze mcp --grant 'fs=rw:{s}'\n", .{std.fs.path.dirnamePosix(inside.?) orelse "/"});
    } else try w.print("  blaze mcp --grant fs=ro:PATH  to read outside {s}\n  blaze mcp --grant fs=rw:PATH  to write\n{s}", .{ cwd, if (net) "" else "  blaze mcp --grant net\n" });
    return out.written();
}

fn contains(text: S, words: []const S) bool {
    return for (words) |word| {
        if (std.mem.find(u8, text, word) != null) break true;
    } else false;
}

const t = std.testing;

test "mcp description is short" {
    var words: usize = 0;
    var each = std.mem.tokenizeAny(u8, description, " \n");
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
    var lines = std.mem.splitScalar(u8, std.mem.trimEnd(u8, whole.?, "\n"), '\n');
    while (lines.next()) |line| {
        if (std.mem.cutPrefix(u8, line, "[")) |note| {
            var numbers = std.mem.tokenizeAny(u8, note, " ,");
            left[0] = try std.fmt.parseInt(usize, numbers.next().?, 10);
            _ = numbers.next();
            left[1] = try std.fmt.parseInt(usize, numbers.next().?, 10);
            continue;
        }
        try t.expect(std.mem.startsWith(u8, line, "row "));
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
    try t.expect(std.unicode.utf8ValidateSlice(got));
    try t.expect(std.mem.find(u8, got, "\n[0 rows, 47232 bytes left out") != null);
}

test "mcp a refusal names the grant" {
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const refused = "Error: Os { code: 1, kind: PermissionDenied, message: \"Operation not permitted\" }\n";
    for ([_]struct { S, bool, []const S, []const S }{
        .{ "std::fs::read_to_string(\"/etc/hosts\")?", false, &.{"'fs=ro:/etc/hosts'"}, &.{ "fs=rw", " net" } },
        .{ "std::fs::write(\"/etc/new\", \"text\")?", false, &.{"'fs=rw:/etc'"}, &.{ "fs=ro", "/w/here" } },
        .{ "ls(\"../other\")", false, &.{"'fs=ro:/w/other'"}, &.{" net"} },
        .{ "std::fs::write(\"x.txt\", \"text\")?", false, &.{"'fs=rw:/w/here'"}, &.{ "fs=ro", " net" } },
        .{ "std::net::TcpStream::connect(\"a:80\")?", false, &.{"--grant net"}, &.{"fs="} },
        .{ "read(NAME)", false, &.{ "fs=ro:PATH", "fs=rw:PATH", "--grant net" }, &.{} },
        .{ "read(NAME)", true, &.{"fs=ro:PATH"}, &.{" net"} },
    }) |case| {
        const got = (try advice(a, case[0], refused, "/w/here", case[1])).?;
        for (case[2]) |part| try t.expect(std.mem.find(u8, got, part) != null);
        for (case[3]) |part| try t.expect(std.mem.find(u8, got, part) == null);
    }
    try t.expect(std.mem.find(u8, (try advice(a, "std::process::Command::new(\"ls\").output()?", refused, "/w", false)).?, "blaze mcp") == null);
    try t.expectEqual(null, try advice(a, "ls(\"/etc\")", "error[E0277]", "/w", false));
    try t.expectEqual(null, try advice(a, "std::net::TcpStream::connect(\"a:80\")?", refused, "/w", true));
}
