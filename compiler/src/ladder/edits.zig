//! `--edits BLAZE PACKAGE SECONDS [SEED]`: edits a copy of a package at random, and compares `blaze check` after each edit
//! with `blaze check --fresh`: the status, the text and the order of its errors. Some checks are killed on the way first.
//!
//! Every seed starts from the package as it was and makes the same edits again. Where the two differ, the package stays,
//! with the files as they were before the edit, and so does the seed.
const std = @import("std");
const files = @import("../project/files.zig");
const commands = @import("commands.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;

/// With one seed.
const most = 60;

const Edit = enum { comment, word, number, sign, remove, move, twice, body, statement, item, undo, manifest };
const Sum = struct { edits: usize = 0, right: usize = 0, quick: usize = 0, killed: usize = 0, instructions: [2]u64 = @splat(0), least: u64 = std.math.maxInt(u64) };
/// `right` is what it had when the last check without errors ran.
const Source = struct { file: S, first: S, right: S, now: S, manifest: bool };

pub fn command(a: A, io: Io, args: []const S, w: *Io.Writer) !u8 {
    if (@import("builtin").os.tag != .macos) return error.EditsNeedMacOS;
    if (args.len < 3 or args.len > 4) {
        try w.writeAll("usage: --edits BLAZE PACKAGE SECONDS [SEED]\n");
        return 2;
    }
    const blaze = args[0];
    const seconds = try std.fmt.parseInt(u64, args[2], 10);
    var seed: u64 = if (args.len == 4) try std.fmt.parseInt(u64, args[3], 10) else 1;
    const given = try Io.Dir.cwd().realPathFileAlloc(io, args[1], a);
    const top = try std.fs.path.join(a, &.{ try files.corpus(a), "..", "edits", try std.fmt.allocPrint(a, "{s}-{d}", .{ std.fs.path.basename(given), seed }) });
    try Io.Dir.cwd().deleteTree(io, top);
    try copy(a, io, given, top);
    const dir = try Io.Dir.cwd().realPathFileAlloc(io, top, a);
    var sources: std.ArrayList(Source) = .empty;
    try collect(a, io, dir, false, &sources);
    if (sources.items.len == 0) return error.NoSources;
    const first = try commands.timed(a, io, &.{ blaze, "check", dir });
    try w.print("{s}: {d} files, status {?d}\n", .{ given, sources.items.len, first.status });
    try w.flush();
    if (first.status != 0) {
        try w.writeAll(first.text);
        return 2;
    }

    const start = Io.Clock.awake.now(io).nanoseconds;
    var sums: [std.enums.values(Edit).len]Sum = @splat(.{});
    var different: usize = 0;
    var texts: std.heap.ArenaAllocator = .init(a);
    defer texts.deinit();
    while (since(io, start) < seconds) : (seed += 1) {
        for (sources.items) |*s| {
            try write(io, s, s.first);
            s.right = s.first;
        }
        _ = texts.reset(.retain_capacity);
        var prng: std.Random.DefaultPrng = .init(seed);
        const random = prng.random();
        var made: usize = 0;
        while (made < most and since(io, start) < seconds) : (made += 1) {
            var arena: std.heap.ArenaAllocator = .init(a);
            defer arena.deinit();
            const m = arena.allocator();
            var old: std.ArrayList(struct { source: *Source, text: S }) = .empty;
            const kind = random.enumValue(Edit);
            // Often in more than one file.
            while (old.items.len < 3) {
                const s = &sources.items[random.uintLessThan(usize, sources.items.len)];
                if (s.manifest != (kind == .manifest)) continue;
                const text = try edited(texts.allocator(), random, kind, s.now, s.first) orelse break;
                try old.append(m, .{ .source = s, .text = s.now });
                try write(io, s, text);
                if (random.uintLessThan(u8, 4) != 0) break;
            }
            if (old.items.len == 0) continue;
            const sum = &sums[@backingInt(kind)];
            // Before, while or after it writes what the next one starts from.
            if (random.uintLessThan(u8, 4) == 0) {
                const after = try std.fmt.allocPrint(m, "{d}", .{1 + random.uintLessThan(u32, 600_000)});
                _ = try std.process.run(m, io, .{ .argv = &.{ "/usr/bin/perl", "-MTime::HiRes=ualarm", "-e", "ualarm shift; exec @ARGV", after, blaze, "check", dir } });
                sum.killed += 1;
            }
            const ran = [2]@TypeOf(first){ try commands.timed(m, io, &.{ blaze, "check", dir }), try commands.timed(m, io, &.{ blaze, "check", "--fresh", dir }) };
            const again = commands.verdict(ran[0].text);
            const whole = commands.verdict(ran[1].text);
            if (ran[0].status != ran[1].status or !std.mem.eql(u8, whole, again)) {
                different += 1;
                const out = try std.fmt.allocPrint(m, "{s}-difference-{d}-{d}", .{ dir, seed, made });
                try Io.Dir.cwd().deleteTree(io, out);
                try copy(m, io, dir, try std.fs.path.join(m, &.{ out, "package" }));
                try Io.Dir.cwd().writeFile(io, .{ .sub_path = try std.fs.path.join(m, &.{ out, "again.txt" }), .data = again });
                try Io.Dir.cwd().writeFile(io, .{ .sub_path = try std.fs.path.join(m, &.{ out, "whole.txt" }), .data = whole });
                try w.print("DIFFERENT: seed {d}, edit {d} ({t}), status {?d} and {?d} from nothing: {s}\n", .{ seed, made, kind, ran[0].status, ran[1].status, out });
                for (old.items, 0..) |o, i| {
                    const name = try std.fmt.allocPrint(m, "before-{d}", .{i});
                    try Io.Dir.cwd().writeFile(io, .{ .sub_path = try std.fs.path.join(m, &.{ out, name }), .data = o.text });
                    try w.print("  {s} was {s}\n", .{ o.source.file, name });
                }
                try w.flush();
                break;
            }
            sum.edits += 1;
            sum.right += @intFromBool(ran[0].status == 0);
            sum.quick += @intFromBool(ran[0].cost.instructions < ran[1].cost.instructions / 20);
            sum.least = @min(sum.least, ran[0].cost.instructions);
            for (&sum.instructions, ran) |*to, x| to.* += x.cost.instructions;
            // What the next check starts from is left by one without errors, so most of the others are taken back. The rest
            // stay for some edits, for errors that come on top of errors.
            if (ran[0].status == 0) {
                for (sources.items) |*s| s.right = s.now;
            } else if (random.uintLessThan(u8, 4) != 0) {
                for (sources.items) |*s| try write(io, s, s.right);
            }
        }
        try w.print("seed {d}: {d} edits, {d} s\n", .{ seed, made, since(io, start) });
        try w.flush();
    }
    for (std.enums.values(Edit), sums) |kind, s| if (s.edits != 0)
        try w.print("{t}: {d} edits, {d} without errors, {d} for less than a twentieth, {d} after a kill; {d} M instructions each, {d} M at least, {d} M from nothing\n", .{ kind, s.edits, s.right, s.quick, s.killed, s.instructions[0] / s.edits / 1_000_000, s.least / 1_000_000, s.instructions[1] / s.edits / 1_000_000 });
    try w.print("{d} differences\n", .{different});
    return if (different == 0) 0 else 1;
}

fn since(io: Io, start: i96) u64 {
    return @intCast(@divTrunc(Io.Clock.awake.now(io).nanoseconds - start, std.time.ns_per_s));
}

fn write(io: Io, s: *Source, text: S) !void {
    if (s.now.ptr == text.ptr) return;
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = s.file, .data = text });
    s.now = text;
}

/// Manifests, and what lies in a `src`.
fn collect(a: A, io: Io, dir: S, in_src: bool, out: *std.ArrayList(Source)) !void {
    const open = try Io.Dir.cwd().openDir(io, dir, .{ .iterate = true });
    defer open.close(io);
    const from = out.items.len;
    var all = open.iterate();
    while (try all.next(io)) |entry| {
        const file = try std.fs.path.join(a, &.{ dir, entry.name });
        if (entry.kind == .directory) {
            if (!std.mem.eql(u8, entry.name, "tests")) try collect(a, io, file, in_src or std.mem.eql(u8, entry.name, "src"), out);
            continue;
        }
        const manifest = std.mem.eql(u8, entry.name, "Cargo.toml");
        if (!manifest and !(in_src and std.mem.endsWith(u8, entry.name, ".rs"))) continue;
        const text = try Io.Dir.cwd().readFileAlloc(io, file, a, .limited(16 << 20));
        try out.append(a, .{ .file = file, .first = text, .right = text, .now = text, .manifest = manifest });
    }
    // A seed names the same edits wherever the package lies.
    std.mem.sort(Source, out.items[from..], {}, struct {
        fn before(_: void, x: Source, y: Source) bool {
            return std.mem.order(u8, x.file, y.file) == .lt;
        }
    }.before);
}

fn copy(a: A, io: Io, from: S, to: S) !void {
    const dir = try Io.Dir.cwd().openDir(io, from, .{ .iterate = true });
    defer dir.close(io);
    try Io.Dir.cwd().createDirPath(io, to);
    var all = dir.iterate();
    while (try all.next(io)) |entry| {
        if (std.mem.eql(u8, entry.name, "target") or std.mem.eql(u8, entry.name, ".git")) continue;
        const names = .{ try std.fs.path.join(a, &.{ from, entry.name }), try std.fs.path.join(a, &.{ to, entry.name }) };
        switch (entry.kind) {
            .directory => try copy(a, io, names[0], names[1]),
            else => try Io.Dir.cwd().writeFile(io, .{ .sub_path = names[1], .data = try Io.Dir.cwd().readFileAlloc(io, names[0], a, .limited(256 << 20)) }),
        }
    }
}

const starts = [_]S{ "fn ", "impl", "struct ", "enum ", "trait ", "type ", "const ", "static ", "use ", "let ", "macro_rules!" };

/// Where an item or a `let` starts, at or after `at`: the first byte of its line.
fn itemFrom(text: S, at: usize) ?usize {
    var line = if (at == 0) 0 else (std.mem.findScalarPos(u8, text, at, '\n') orelse return null) + 1;
    while (line < text.len) {
        const end = std.mem.findScalarPos(u8, text, line, '\n') orelse text.len;
        var words = std.mem.trimStart(u8, text[line..end], " \t");
        if (std.mem.startsWith(u8, words, "pub")) words = words[(std.mem.findScalar(u8, words, ' ') orelse words.len - 1) + 1 ..];
        for (starts) |s| if (std.mem.startsWith(u8, words, s)) return line;
        line = end + 1;
    }
    return null;
}

/// The end of the line on which what starts at `from` ends. It counts brackets and knows no strings: a wrong guess is
/// an edit as good as any.
fn itemEnd(text: S, from: usize) usize {
    var depth: usize = 0;
    for (text[from..], from..) |b, i| {
        switch (b) {
            '{', '(', '[' => depth += 1,
            '}', ')', ']' => depth -|= 1,
            else => {},
        }
        if (depth == 0 and (b == '}' or b == ';')) return (std.mem.findScalarPos(u8, text, i, '\n') orelse text.len - 1) + 1;
    }
    return text.len;
}

fn isWord(b: u8) bool {
    return std.ascii.isAlphanumeric(b) or b == '_';
}
/// The word at or after `at`.
fn wordFrom(text: S, at: usize) ?[2]usize {
    var i = at;
    while (i < text.len and isWord(text[i])) i += 1;
    while (i < text.len and !isWord(text[i])) i += 1;
    if (i == text.len) return null;
    const start = i;
    while (i < text.len and isWord(text[i])) i += 1;
    return .{ start, i };
}

fn put(a: A, text: S, from: usize, to: usize, new: S) !S {
    return std.mem.concat(a, u8, &.{ text[0..from], new, text[to..] });
}

/// What is between the brackets of a function after `at`.
fn bodyFrom(text: S, at: usize) ?[2]usize {
    var i = at;
    while (std.mem.findPos(u8, text, i, "fn ")) |f| {
        var depth: usize = 0;
        const open = for (text[f..], f..) |b, k| {
            // The length of an array type has a `;` before it.
            if (depth == 0 and (b == '{' or b == ';')) break k;
            switch (b) {
                '(', '[' => depth += 1,
                ')', ']' => depth -|= 1,
                else => {},
            }
        } else return null;
        if (text[open] == '{') return .{ open + 1, itemEnd(text, open) -| 2 };
        i = open;
    }
    return null;
}

const statements = [_]S{
    " let _blaze = 1u32;",
    " let _blaze = |x: u32| x;",
    " blaze_unknown();",
    " let _blaze: bool = 1u8;",
    " fn blaze_inner() -> u32 { 1 }",
    " let _blaze = String::new(); drop(_blaze); drop(_blaze);",
    " let _blaze = [1u32, 2].iter().map(|x| x + 1).sum::<u32>();",
};

/// Null where the file has nothing to edit in this way. `first` is the text that it had at the start.
fn edited(a: A, random: std.Random, kind: Edit, text: S, first: S) A.Error!?S {
    if (text.len == 0) return null;
    const at = random.uintLessThan(usize, text.len);
    switch (kind) {
        .comment => {
            const line = (std.mem.findScalarPos(u8, text, at, '\n') orelse return null) + 1;
            return try put(a, text, line, line, "// said\n");
        },
        // Another word that stands near.
        .word => {
            const to = wordFrom(text, at) orelse return null;
            const from = wordFrom(text, at -| random.uintLessThan(usize, 2000)) orelse return null;
            return try put(a, text, to[0], to[1], text[from[0]..from[1]]);
        },
        .number => {
            const digit = std.mem.findAnyPos(u8, text, at, "0123456789") orelse return null;
            return try put(a, text, digit, digit + 1, &.{'0' + random.uintLessThan(u8, 10)});
        },
        .sign => {
            const signs = [_]S{ "&", "mut ", "?", "'static ", "pub ", "unsafe ", "const ", "move ", ".clone()", "*" };
            const sign = signs[random.uintLessThan(usize, signs.len)];
            if (random.boolean()) if (std.mem.findPos(u8, text, at, sign)) |i| return try put(a, text, i, i + sign.len, "");
            const word = wordFrom(text, at) orelse return null;
            return try put(a, text, word[0], word[0], sign);
        },
        .remove, .move, .twice => {
            const from = itemFrom(text, at) orelse return null;
            const end = itemEnd(text, from);
            if (kind == .remove) return try put(a, text, from, end, "");
            const rest = if (kind == .move) try put(a, text, from, end, "") else text;
            const to = itemFrom(rest, random.uintLessThan(usize, rest.len + 1)) orelse return null;
            return try put(a, rest, to, to, text[from..end]);
        },
        .body => {
            const in = bodyFrom(text, at) orelse return null;
            if (in[0] >= in[1]) return null;
            const small = [_]Edit{ .word, .number, .sign };
            const new = try edited(a, random, small[random.uintLessThan(usize, small.len)], text[in[0]..in[1]], "") orelse return null;
            return try put(a, text, in[0], in[1], new);
        },
        .statement => {
            const in = bodyFrom(text, at) orelse return null;
            // Another number in one that is there.
            if (random.boolean()) if (std.mem.findPos(u8, text, at, "_blaze = 1u32")) |i| return try put(a, text, i + 9, i + 10, &.{'0' + random.uintLessThan(u8, 10)});
            return try put(a, text, in[0], in[0], statements[random.uintLessThan(usize, statements.len)]);
        },
        .item => {
            const to = itemFrom(text, at) orelse return null;
            // Few names, so that one is there twice now and then, and calls find one often.
            const name, const other = .{ random.uintLessThan(u32, 40), random.uintLessThan(u32, 40) };
            return try put(a, text, to, to, try switch (random.uintLessThan(u8, 9)) {
                0, 1 => std.fmt.allocPrint(a, "fn blaze_item_{d}() -> u32 {{ {d} }}\n", .{ name, other }),
                2 => std.fmt.allocPrint(a, "/// Said.\npub fn blaze_item_{d}() -> u32 {{ blaze_item_{d}() }}\n", .{ name, other }),
                3 => std.fmt.allocPrint(a, "pub(crate) fn blaze_item_{d}() -> u32 {{ let f = |x: u32| x + crate::blaze_item_{d}(); f(1) }}\n", .{ name, other }),
                4 => std.fmt.allocPrint(a, "const fn blaze_item_{d}<T: Copy, const N: usize>(x: T) -> [T; N] {{ [x; N] }}\n", .{name}),
                // Right only in an impl.
                5 => std.fmt.allocPrint(a, "pub fn blaze_item_{d}(&self) -> u32 {{ {d} }}\n", .{ name, other }),
                6 => std.fmt.allocPrint(a, "fn blaze_item_{d}(&self) -> u32 {{ self.blaze_item_{d}() }}\n", .{ name, other }),
                7 => std.fmt.allocPrint(a, "fn blaze_item_{d}<'q>(&'q self) -> &'q Self {{ let _ = Self::blaze_item_{d}; self }}\n", .{ name, other }),
                else => std.fmt.allocPrint(a, "fn blaze_item_{d}(x: &str) -> u32 {{ x }}\n", .{name}),
            });
        },
        .undo => return if (std.mem.eql(u8, text, first)) null else first,
        // Without a dependency, a feature, or a word that the format needs.
        .manifest => {
            if (!std.mem.eql(u8, text, first)) return first;
            const line = (std.mem.findScalarPos(u8, text, at, '\n') orelse return null) + 1;
            return try put(a, text, line, std.mem.findScalarPos(u8, text, line, '\n') orelse text.len, "");
        },
    }
}

test "ladder edits cut whole items" {
    const t = std.testing;
    const text = "use a::b;\n    pub fn f() -> [u8; 2] {\n        g();\n    }\nimpl X for Y {}\n";
    const from = itemFrom(text, 3).?;
    try t.expectEqualStrings("    pub fn f() -> [u8; 2] {\n        g();\n    }\n", text[from..itemEnd(text, from)]);
    try t.expectEqualStrings("impl X for Y {}\n", text[itemFrom(text, from + 1).?..]);
    var prng: std.Random.DefaultPrng = .init(1);
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    try t.expectEqualStrings("\n        g();\n    ", text[bodyFrom(text, 0).?[0]..bodyFrom(text, 0).?[1]]);
    for (0..400) |i| _ = try edited(arena.allocator(), prng.random(), @fromBackingInt(@as(u4, @intCast(i % std.enums.values(Edit).len))), text, "");
    try t.expectEqual(null, try edited(arena.allocator(), prng.random(), .word, "", ""));
}
