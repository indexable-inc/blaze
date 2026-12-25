//! `blaze know`: facts about this repository that check themselves.
//!
//! Facts live in `compiler/know.md`. Each names the text that must still be in the
//! tree for it to be true. A lookup tests that first, so a fact the code has
//! outgrown is reported as broken and its advice is never shown.
const std = @import("std");
const Io = std.Io;
const Allocator = std.mem.Allocator;
const Bytes = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;
const testing = std.testing;

pub const path = "compiler/know.md";
const gone = "is gone";
const max_file = 64 * 1024 * 1024;

/// One condition on the tree, written `holds: <file> has|lacks `text``.
pub const Check = struct {
    file: Bytes,
    want: union(enum) { exists, has: Bytes, lacks: Bytes, tests: Bytes },

    fn parse(line: Bytes) !Check {
        if (mem.endsWith(u8, line, " tests")) {
            const file = line[0 .. line.len - " tests".len];
            if (file.len == 0 or mem.findScalar(u8, file, ' ') != null) return error.BadCheck;
            return .{ .file = file, .want = .{ .tests = "" } };
        }
        const open = mem.findScalar(u8, line, '`') orelse {
            if (line.len == 0 or mem.findScalar(u8, line, ' ') != null) return error.BadCheck;
            return .{ .file = line, .want = .exists };
        };
        if (line.len < open + 3 or line[line.len - 1] != '`') return error.BadCheck;
        const text = line[open + 1 .. line.len - 1];
        const head = mem.trimEnd(u8, line[0..open], " ");
        const space = mem.findScalar(u8, head, ' ') orelse return error.BadCheck;
        const verb = mem.trim(u8, head[space..], " ");
        const file = head[0..space];
        if (mem.eql(u8, verb, "has")) return .{ .file = file, .want = .{ .has = text } };
        if (mem.eql(u8, verb, "lacks")) return .{ .file = file, .want = .{ .lacks = text } };
        return error.BadCheck;
    }
};

pub const Fact = struct {
    line: u32,
    claim: Bytes,
    /// Paths this fact is about, besides the ones it checks.
    about: []const Bytes,
    checks: []const Check,
    /// Date of an observation about the machine, which no file can confirm.
    seen: Bytes,
    body: Bytes,

    /// Every word must match. A path matches facts about it, its parents or its children.
    fn matches(fact: Fact, words: []const Bytes) bool {
        for (words) |word| {
            if (std.ascii.findIgnoreCase(fact.claim, word) != null) continue;
            if (std.ascii.findIgnoreCase(fact.body, word) != null) continue;
            for (fact.about) |p| {
                if (related(p, word)) break;
            } else for (fact.checks) |c| {
                if (related(c.file, word)) break;
            } else return false;
        }
        return true;
    }
};

/// A lone `Cargo.toml` is about every directory below it, which says nothing, so
/// parents count only from a real directory.
fn related(raw_known: Bytes, raw_asked: Bytes) bool {
    const known = mem.trimEnd(u8, raw_known, "/");
    const asked = mem.trimEnd(u8, if (mem.startsWith(u8, raw_asked, "./")) raw_asked[2..] else raw_asked, "/");
    return within(known, asked) or within(asked, known) or
        (mem.findScalar(u8, asked, '/') == null and std.ascii.findIgnoreCase(known, asked) != null);
}

fn within(child: Bytes, parent: Bytes) bool {
    return parent.len != 0 and mem.startsWith(u8, child, parent) and
        (child.len == parent.len or child[parent.len] == '/');
}

pub const Problem = struct { line: u32, what: Bytes };

pub const Facts = struct { list: []const Fact, problem: ?Problem = null };

/// Text before the first `## ` heading is for readers and is skipped.
pub fn parse(a: Allocator, text: Bytes) !Facts {
    var list: ArrayList(Fact) = .empty;
    var about: ArrayList(Bytes) = .empty;
    var checks: ArrayList(Check) = .empty;
    var fact: ?Fact = null;
    var body_start: ?usize = null;
    var at: usize = 0;
    var number: u32 = 0;
    while (at <= text.len) {
        const end = mem.findScalarPos(u8, text, at, '\n') orelse text.len;
        const line = mem.trimEnd(u8, text[at..end], " \r");
        number += 1;
        const heading = mem.startsWith(u8, line, "## ");
        if (heading) {
            if (fact) |done| {
                if (try finish(a, done, &about, &checks, text[body_start orelse at .. at], &list)) |p| {
                    return .{ .list = &.{}, .problem = p };
                }
                body_start = null;
            }
        }
        if (heading) {
            fact = .{ .line = number, .claim = line[3..], .about = &.{}, .checks = &.{}, .seen = "", .body = "" };
        } else if (fact) |*open| {
            if (body_start == null and line.len != 0) {
                if (field(line, "holds:")) |v| {
                    try checks.append(a, Check.parse(v) catch
                        return .{
                            .list = &.{},
                            .problem = .{
                                .line = number,
                                .what = "write `holds: <file>`, `holds: <ledger> tests`, `holds: <file> has `text`` or `holds: <file> lacks `text``",
                            },
                        });
                } else if (field(line, "about:")) |v| {
                    var it = mem.tokenizeAny(u8, v, ", ");
                    while (it.next()) |p| try about.append(a, p);
                } else if (field(line, "seen:")) |v| {
                    open.seen = v;
                } else body_start = at;
            }
        }
        at = end + 1;
    }
    if (fact) |done| {
        if (try finish(a, done, &about, &checks, text[body_start orelse text.len ..], &list)) |p| {
            return .{ .list = &.{}, .problem = p };
        }
    }
    return .{ .list = try list.toOwnedSlice(a) };
}

fn finish(
    a: Allocator,
    open: Fact,
    about: *ArrayList(Bytes),
    checks: *ArrayList(Check),
    body: Bytes,
    list: *ArrayList(Fact),
) !?Problem {
    if (checks.items.len == 0 and open.seen.len == 0)
        return .{ .line = open.line, .what = "needs a `holds:` check, or `seen: <date>` if no file can confirm it" };
    var fact = open;
    fact.about = try about.toOwnedSlice(a);
    fact.checks = try checks.toOwnedSlice(a);
    fact.body = mem.trim(u8, body, " \r\n");
    try list.append(a, fact);
    return null;
}

fn field(line: Bytes, name: Bytes) ?Bytes {
    return if (mem.startsWith(u8, line, name)) mem.trim(u8, line[name.len..], " ") else null;
}

/// Reads each named file once however many facts mention it.
pub const Tree = struct {
    a: Allocator,
    io: Io,
    dir: Io.Dir,
    files: std.StringHashMapUnmanaged(?Bytes) = .empty,

    fn read(tree: *Tree, file: Bytes) !?Bytes {
        const slot = try tree.files.getOrPut(tree.a, file);
        if (!slot.found_existing) {
            slot.value_ptr.* = tree.dir.readFileAlloc(
                tree.io,
                file,
                tree.a,
                .limited(max_file),
            ) catch |err| switch (err) {
                error.FileNotFound, error.NotDir => null,
                error.IsDir => "",
                else => {
                    _ = tree.files.remove(file);
                    return err;
                },
            };
        }
        return slot.value_ptr.*;
    }

    fn linkedTest(tree: *Tree, file: Bytes, link: Bytes) !bool {
        const sep = mem.find(u8, link, "](") orelse return false;
        if (sep < 2 or link[0] != '[' or link[link.len - 1] != ')') return false;
        const name = link[1..sep];
        const target = link[sep + 2 .. link.len - 1];
        const source = try std.fs.path.join(tree.a, &.{ std.fs.path.dirname(file) orelse ".", target });
        const code = try tree.a.dupeSentinel(u8, try tree.read(source) orelse return false, 0);
        var tokens = std.zig.Tokenizer.init(code);
        while (true) {
            const token = tokens.next();
            if (token.tag == .eof) return false;
            if (token.tag != .keyword_test) continue;
            const literal = tokens.next();
            if (literal.tag == .string_literal and
                mem.eql(u8, code[literal.loc.start + 1 .. literal.loc.end - 1], name))
            {
                return true;
            }
        }
    }

    /// The first check that fails, or null when the fact holds.
    pub fn broken(tree: *Tree, fact: Fact) !?Check {
        for (fact.checks) |c| {
            const text = try tree.read(c.file) orelse return c;
            const ok = switch (c.want) {
                .tests => {
                    var rows = mem.tokenizeScalar(u8, text, '\n');
                    while (rows.next()) |raw| {
                        const line = mem.trim(u8, raw, " \t\r");
                        if (line.len == 0 or line[0] != '|') continue;
                        const row = if (line[line.len - 1] == '|') line[0 .. line.len - 1] else line;
                        // Written forms can contain escaped pipes.
                        var cells = mem.splitBackwardsScalar(u8, row, '|');
                        const link = mem.trim(u8, cells.next().?, " \t");
                        const state = mem.trim(u8, cells.next() orelse continue, " \t");
                        if (mem.eql(u8, link, "done") or
                            (mem.eql(u8, state, "done") and !try tree.linkedTest(c.file, link)))
                            return .{ .file = c.file, .want = .{ .tests = row } };
                    }
                    continue;
                },
                .exists => true,
                .has => |want| mem.find(u8, text, want) != null,
                .lacks => |want| mem.find(u8, text, want) == null,
            };
            if (!ok) return c;
        }
        return null;
    }
};

const usage =
    \\usage: blaze know [--check] [path or word]...
    \\
    \\  blaze know                      List every fact
    \\  blaze know packages/core        Facts about a path
    \\  blaze know native code          Facts that mention every word
    \\  blaze know --check              Exit 1 if any fact no longer holds
    \\
    \\Facts live in compiler/know.md. Add one by editing it.
    \\
;

pub fn command(a: Allocator, io: Io, start: Io.Dir, args: []const Bytes, out: *Io.Writer) !u8 {
    var words: ArrayList(Bytes) = .empty;
    var only_check = false;
    for (args) |arg| {
        if (mem.eql(u8, arg, "--check")) {
            only_check = true;
        } else if (mem.eql(u8, arg, "--help") or mem.startsWith(u8, arg, "-")) {
            try out.writeAll(usage);
            return if (mem.eql(u8, arg, "--help")) 0 else 2;
        } else {
            try words.append(a, arg);
        }
    }

    // The nearest parent with a fact file is the repository root.
    var dir = start;
    var prefix: Bytes = "";
    const text = for (0..64) |_| {
        if (dir.readFileAlloc(io, path, a, .limited(max_file))) |found| {
            break found;
        } else |err| if (err != error.FileNotFound) {
            return err;
        }
        prefix = try std.fmt.allocPrint(a, "{s}../", .{prefix});
        dir = start.openDir(io, prefix, .{}) catch break null;
    } else null;
    const source = text orelse {
        try out.print("no {s} here or in any parent directory\n", .{path});
        return 1;
    };

    const facts = try parse(a, source);
    if (facts.problem) |p| {
        try out.print("{s}:{d}: {s}\n", .{ path, p.line, p.what });
        return 1;
    }
    var tree: Tree = .{ .a = a, .io = io, .dir = dir };
    var shown: usize = 0;
    var bad: ArrayList(struct { fact: Fact, check: Check }) = .empty;
    for (facts.list) |fact| {
        if (!fact.matches(words.items)) continue;
        if (try tree.broken(fact)) |c| {
            try bad.append(a, .{ .fact = fact, .check = c });
            continue;
        }
        shown += 1;
        if (only_check) continue;
        if (words.items.len == 0) {
            try out.print("{s}\n", .{fact.claim});
            continue;
        }
        try out.print("{s}", .{fact.claim});
        if (fact.seen.len != 0) try out.print("  (seen {s})", .{fact.seen});
        try out.print("\n{s}\n\n", .{fact.body});
    }
    for (bad.items) |b| {
        try out.print("{s}:{d}: no longer holds: {s}\n  {s} ", .{ path, b.fact.line, b.fact.claim, b.check.file });
        switch (b.check.want) {
            .tests => |row| if (row.len == 0)
                try out.writeAll(gone)
            else
                try out.print("missing test for {s}", .{row}),
            .exists => try out.writeAll(gone),
            .has => |t| if (try tree.read(b.check.file) == null)
                try out.writeAll(gone)
            else
                try out.print("no longer has `{s}`", .{t}),
            .lacks => |t| if (try tree.read(b.check.file) == null)
                try out.writeAll(gone)
            else
                try out.print("now has `{s}`", .{t}),
        }
        try out.writeAll(". Correct the fact or delete it.\n");
    }
    if (only_check) {
        try out.print("{d} facts hold, {d} do not\n", .{ shown, bad.items.len });
        return @intFromBool(bad.items.len != 0);
    }
    if (shown + bad.items.len == 0) {
        try out.writeAll("No fact matches. Run `blaze know` to list them all.\n");
        return 1;
    }
    return 0;
}

test "a fact shows only while the tree agrees with it" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "compiler");
    try tmp.dir.createDirPath(io, "src/deep");
    try tmp.dir.writeFile(io, .{ .sub_path = "src/a.zig", .data = "fn keep() void {}" });
    try tmp.dir.writeFile(io, .{ .sub_path = path, .data =
        \\Notes for readers.
        \\## Keep stays
        \\holds: src/a.zig has `fn keep`
        \\holds: src/a.zig lacks `unsafe`
        \\Because callers patch it.
        \\
        \\Second paragraph.
        \\## Drop was removed
        \\about: src/deep
        \\holds: src/a.zig has `fn drop`
        \\Secret advice.
        \\## Laptops sleep
        \\seen: 2026-12-21
        \\Plug it in.
    });

    const run = struct {
        fn f(arena_: Allocator, dir: Io.Dir, args: []const Bytes, code: u8) ![]const u8 {
            var w: Io.Writer.Allocating = .init(arena_);
            try testing.expectEqual(code, try command(arena_, testing.io, dir, args, &w.writer));
            return w.written();
        }
    }.f;
    const has = struct {
        fn f(text: []const u8, want: []const u8) !void {
            if (mem.find(u8, text, want) == null) {
                std.debug.print("missing '{s}' in:\n{s}\n", .{ want, text });
                return error.Missing;
            }
        }
    }.f;

    const all = try run(a, tmp.dir, &.{}, 0);
    try has(all, "Keep stays\n");
    try has(all, "src/a.zig no longer has `fn drop`");
    const by_path = try run(a, tmp.dir, &.{"src/a.zig"}, 0);
    try has(by_path, "Second paragraph.");
    try testing.expect(mem.find(u8, by_path, "Secret advice") == null);
    try has(try run(a, tmp.dir, &.{ "laptops", "plug" }, 0), "(seen 2026-12-21)");
    try has(try run(a, tmp.dir, &.{"nothing-here"}, 1), "No fact matches");
    try has(try run(a, tmp.dir, &.{"--check"}, 1), "2 facts hold, 1 do not");
    // It works from any directory below the root.
    var deep = try tmp.dir.openDir(io, "src/deep", .{});
    defer deep.close(io);
    try has(try run(a, deep, &.{"keep"}, 0), "Because callers patch it.");

    try tmp.dir.writeFile(io, .{ .sub_path = path, .data = "## No proof\nTrust me.\n" });
    try has(try run(a, tmp.dir, &.{}, 1), "know.md:1: needs a `holds:` check");
}

test "every fact about this repository holds" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var out: Io.Writer.Allocating = .init(arena.allocator());
    const code = try command(arena.allocator(), testing.io, .cwd(), &.{"--check"}, &out.writer);
    if (code != 0) std.debug.print("{s}", .{out.written()});
    try testing.expectEqual(@as(u8, 0), code);
}

test "rust.ext_types ledger requires exact Zig test declarations" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(testing.io, .{ .sub_path = "a.zig", .data = "// test \"old\" {}\ntest \"current\" {}" });
    const fact = (try parse(a, "## Tests\nholds: ledger.md tests\n")).list[0];
    for ([_]struct { row: Bytes, broken: bool }{
        .{ .row = "| A \\| B | done | [current](a.zig) |", .broken = false },
        .{ .row = "| A | pending | — |", .broken = false },
        .{ .row = "| A | done | [old](a.zig) |", .broken = true },
        .{ .row = "| A | done | [current](gone.zig) |", .broken = true },
        .{ .row = "| A | done | |", .broken = true },
        .{ .row = "| A | done | — |", .broken = true },
    }) |case| {
        try tmp.dir.writeFile(testing.io, .{ .sub_path = "ledger.md", .data = case.row });
        var tree: Tree = .{ .a = a, .io = testing.io, .dir = tmp.dir };
        try testing.expectEqual(case.broken, try tree.broken(fact) != null);
    }
}
