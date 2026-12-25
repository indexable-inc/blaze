//! `--edits BLAZE PACKAGE EDITS [SEED]` compares incremental and fresh checks after seeded edits to a copy.
//! Each attempt counts even if no source accepts that edit.
//!
//! Every seed starts from the package as it was and makes the same edits again. Where the two differ, the package
//! stays, with the files as they were before the edit, and so does the seed.
const std = @import("std");
const files = @import("../project/files.zig");
const commands = @import("commands.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const Random = std.Random;
const fmt = std.fmt;
const fs = std.fs;
const mem = std.mem;

/// With one seed.
const most = 60;

const Batch = struct { seed: u64, attempts: usize };
const Plan = struct {
    seed: u64,
    left: u64,

    fn init(seed: u64, attempts: u64) !Plan {
        if (attempts == 0) return error.NoEditAttempts;
        if ((attempts - 1) / most > std.math.maxInt(u64) - seed) return error.EditSeedOverflow;
        return .{ .seed = seed, .left = attempts };
    }

    fn next(plan: *Plan) ?Batch {
        if (plan.left == 0) return null;
        const batch: Batch = .{ .seed = plan.seed, .attempts = @intCast(@min(most, plan.left)) };
        plan.left -= batch.attempts;
        if (plan.left != 0) plan.seed += 1;
        return batch;
    }
};

const Edit = enum { comment, word, number, sign, remove, move, twice, body, statement, item, undo, manifest };
const Sum = struct { attempts: u64 = 0, checked: u64 = 0, right: u64 = 0 };
/// `right` is what it had when the last check without errors ran.
const Source = struct { file: S, first: S, right: S, now: S, manifest: bool };

pub fn command(a: A, io: Io, args: []const S, w: *Io.Writer) !u8 {
    if (args.len < 3 or args.len > 4) {
        try w.writeAll("usage: --edits BLAZE PACKAGE EDITS [SEED]\n");
        return 2;
    }
    const blaze = args[0];
    const attempts = try fmt.parseInt(u64, args[2], 10);
    const seed = if (args.len == 4) try fmt.parseInt(u64, args[3], 10) else 1;
    var plan = Plan.init(seed, attempts) catch |err| {
        try w.print("invalid edit count {d} for seed {d}: {t}\n", .{ attempts, seed, err });
        return 2;
    };
    const given = try Io.Dir.cwd().realPathFileAlloc(io, args[1], a);
    const top = try fs.path.join(
        a,
        &.{ try files.corpus(a), "..", "edits", try fmt.allocPrint(a, "{s}-{d}", .{ fs.path.basename(given), seed }) },
    );
    try Io.Dir.cwd().deleteTree(io, top);
    try copy(a, io, given, top);
    const dir = try Io.Dir.cwd().realPathFileAlloc(io, top, a);
    var sources: std.ArrayList(Source) = .empty;
    try collect(a, io, dir, false, &sources);
    if (sources.items.len == 0) return error.NoSources;
    const pools = ordered(sources.items);
    const first = try check(a, io, &.{ blaze, "check", dir });
    try w.print("{s}: {d} files, status {?d}\n", .{ given, sources.items.len, first.status });
    try w.flush();
    if (first.status != 0) {
        try w.writeAll(first.text);
        return 2;
    }

    var sums: [std.enums.values(Edit).len]Sum = @splat(.{});
    var different: u64 = 0;
    var texts: std.heap.ArenaAllocator = .init(a);
    defer texts.deinit();
    while (plan.next()) |batch| {
        for (sources.items) |*s| {
            try write(io, s, s.first);
            s.right = s.first;
        }
        _ = texts.reset(.retain_capacity);
        var prng: Random.DefaultPrng = .init(batch.seed);
        const random = prng.random();
        var checked: usize = 0;
        for (0..batch.attempts) |made| {
            var arena: std.heap.ArenaAllocator = .init(a);
            defer arena.deinit();
            const m = arena.allocator();
            var old: std.ArrayList(struct { source: *Source, text: S }) = .empty;
            const kind = random.enumValue(Edit);
            const sum = &sums[@backingInt(kind)];
            sum.attempts += 1;
            const pool = if (kind == .manifest) pools.manifests else pools.rust;
            if (pool.len == 0) continue;
            // Often in more than one file.
            while (old.items.len < 3) {
                const s = &pool[random.uintLessThan(usize, pool.len)];
                const text = try edited(texts.allocator(), random, kind, s.now, s.first) orelse break;
                try old.append(m, .{ .source = s, .text = s.now });
                try write(io, s, text);
                if (random.uintLessThan(u8, 4) != 0) break;
            }
            if (old.items.len == 0) continue;
            const ran = [2]Check{
                try check(m, io, &.{ blaze, "check", dir }),
                try check(m, io, &.{ blaze, "check", "--fresh", dir }),
            };
            for (ran) |result| {
                if (result.status == null or result.status.? > 1) {
                    try w.print("incomplete check at seed {d}, edit {d}: {s}\n", .{ batch.seed, made, result.text });
                    return 2;
                }
            }
            sum.checked += 1;
            checked += 1;
            const again = ran[0].text;
            const whole = ran[1].text;
            if (ran[0].status != ran[1].status or !mem.eql(u8, whole, again)) {
                different += 1;
                const out = try fmt.allocPrint(m, "{s}-difference-{d}-{d}", .{ dir, batch.seed, made });
                try Io.Dir.cwd().deleteTree(io, out);
                try copy(m, io, dir, try fs.path.join(m, &.{ out, "package" }));
                try Io.Dir.cwd().writeFile(io, .{
                    .sub_path = try fs.path.join(m, &.{ out, "again.txt" }),
                    .data = again,
                });
                try Io.Dir.cwd().writeFile(io, .{
                    .sub_path = try fs.path.join(m, &.{ out, "whole.txt" }),
                    .data = whole,
                });
                try w.print("DIFFERENT: seed {d}, edit {d} ({t}), status {?d} and {?d} from nothing: {s}\n", .{
                    batch.seed,
                    made,
                    kind,
                    ran[0].status,
                    ran[1].status,
                    out,
                });
                for (old.items, 0..) |o, i| {
                    const name = try fmt.allocPrint(m, "before-{d}", .{i});
                    try Io.Dir.cwd().writeFile(io, .{
                        .sub_path = try fs.path.join(m, &.{ out, name }),
                        .data = o.text,
                    });
                    try w.print("  {s} was {s}\n", .{ o.source.file, name });
                }
                try w.flush();
                for (sources.items) |*s| try write(io, s, s.right);
                continue;
            }
            sum.right += @intFromBool(ran[0].status == 0);
            // What the next check starts from is left by one without errors, so most of the others are taken back. The
            // rest stay for some edits, for errors that come on top of errors.
            if (ran[0].status == 0) {
                for (sources.items) |*s| s.right = s.now;
            } else if (random.uintLessThan(u8, 4) != 0) {
                for (sources.items) |*s| try write(io, s, s.right);
            }
        }
        try w.print("seed {d}: {d} attempts, {d} checked\n", .{ batch.seed, batch.attempts, checked });
        try w.flush();
    }
    for (std.enums.values(Edit), sums) |kind, s| if (s.attempts != 0)
        try w.print("{t}: {d} attempts, {d} checked, {d} without errors\n", .{ kind, s.attempts, s.checked, s.right });
    if (!compared(&sums)) {
        try w.writeAll("incomplete: no edit produced a comparison. Increase EDITS or choose another seed.\n");
        return 2;
    }
    try w.print("{d} differences\n", .{different});
    return if (different == 0) 0 else 1;
}

fn compared(sums: []const Sum) bool {
    for (sums) |sum| if (sum.checked != 0) return true;
    return false;
}

test "ladder edits require at least one completed comparison" {
    try std.testing.expect(!compared(&.{.{ .attempts = 2 }}));
    try std.testing.expect(compared(&.{ .{}, .{ .attempts = 1, .checked = 1 } }));
}

const Check = struct { status: ?u8, text: S };

fn check(a: A, io: Io, argv: []const S) !Check {
    const got = try std.process.run(a, io, .{
        .argv = argv,
        .stdout_limit = .limited(1 << 20),
        .stderr_limit = .limited(256 << 20),
    });
    return .{ .status = if (got.term == .exited) got.term.exited else null, .text = commands.verdict(got.stderr) };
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
    var all = open.iterate();
    while (try all.next(io)) |entry| {
        const file = try fs.path.join(a, &.{ dir, entry.name });
        if (entry.kind == .directory) {
            if (!mem.eql(u8, entry.name, "tests")) {
                try collect(a, io, file, in_src or mem.eql(u8, entry.name, "src"), out);
            }
            continue;
        }
        const manifest = mem.eql(u8, entry.name, "Cargo.toml");
        if (!manifest and !(in_src and mem.endsWith(u8, entry.name, ".rs"))) continue;
        const text = try Io.Dir.cwd().readFileAlloc(io, file, a, .limited(16 << 20));
        try out.append(a, .{ .file = file, .first = text, .right = text, .now = text, .manifest = manifest });
    }
}

/// A single draw always selects an eligible file, independent of directory iteration order.
fn ordered(sources: []Source) struct { rust: []Source, manifests: []Source } {
    mem.sort(Source, sources, {}, struct {
        fn before(_: void, x: Source, y: Source) bool {
            if (x.manifest != y.manifest) return !x.manifest;
            return mem.order(u8, x.file, y.file) == .lt;
        }
    }.before);
    const split = for (sources, 0..) |s, i| {
        if (s.manifest) break i;
    } else sources.len;
    return .{ .rust = sources[0..split], .manifests = sources[split..] };
}

fn copy(a: A, io: Io, from: S, to: S) !void {
    const dir = try Io.Dir.cwd().openDir(io, from, .{ .iterate = true });
    defer dir.close(io);
    try Io.Dir.cwd().createDirPath(io, to);
    var all = dir.iterate();
    while (try all.next(io)) |entry| {
        if (mem.eql(u8, entry.name, "target") or mem.eql(u8, entry.name, ".git")) continue;
        const names = .{ try fs.path.join(a, &.{ from, entry.name }), try fs.path.join(a, &.{ to, entry.name }) };
        switch (entry.kind) {
            .directory => try copy(a, io, names[0], names[1]),
            else => try Io.Dir.cwd().writeFile(io, .{
                .sub_path = names[1],
                .data = try Io.Dir.cwd().readFileAlloc(io, names[0], a, .limited(256 << 20)),
            }),
        }
    }
}

const starts = [_]S{
    "fn ",     "impl", "struct ", "enum ",        "trait ", "type ", "const ",
    "static ", "use ", "let ",    "macro_rules!",
};

/// Where an item or a `let` starts, at or after `at`: the first byte of its line.
fn itemFrom(text: S, at: usize) ?usize {
    var line = if (at == 0) 0 else (mem.findScalarPos(u8, text, at, '\n') orelse return null) + 1;
    while (line < text.len) {
        const end = mem.findScalarPos(u8, text, line, '\n') orelse text.len;
        var words = mem.trimStart(u8, text[line..end], " \t");
        if (mem.startsWith(u8, words, "pub")) {
            words = words[(mem.findScalar(u8, words, ' ') orelse words.len - 1) + 1 ..];
        }
        for (starts) |s| if (mem.startsWith(u8, words, s)) return line;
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
        if (depth == 0 and (b == '}' or b == ';')) {
            return (mem.findScalarPos(u8, text, i, '\n') orelse text.len - 1) + 1;
        }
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
    return mem.concat(a, u8, &.{ text[0..from], new, text[to..] });
}

/// What is between the brackets of a function after `at`.
fn bodyFrom(text: S, at: usize) ?[2]usize {
    var i = at;
    while (mem.findPos(u8, text, i, "fn ")) |f| {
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
fn edited(a: A, random: Random, kind: Edit, text: S, first: S) A.Error!?S {
    if (text.len == 0) return null;
    const at = random.uintLessThan(usize, text.len);
    switch (kind) {
        .comment => {
            const line = (mem.findScalarPos(u8, text, at, '\n') orelse return null) + 1;
            return try put(a, text, line, line, "// said\n");
        },
        // Another word that stands near.
        .word => {
            const to = wordFrom(text, at) orelse return null;
            const from = wordFrom(text, at -| random.uintLessThan(usize, 2000)) orelse return null;
            return try put(a, text, to[0], to[1], text[from[0]..from[1]]);
        },
        .number => {
            const digit = mem.findAnyPos(u8, text, at, "0123456789") orelse return null;
            return try put(a, text, digit, digit + 1, &.{'0' + random.uintLessThan(u8, 10)});
        },
        .sign => {
            const signs = [_]S{ "&", "mut ", "?", "'static ", "pub ", "unsafe ", "const ", "move ", ".clone()", "*" };
            const sign = signs[random.uintLessThan(usize, signs.len)];
            if (random.boolean()) if (mem.findPos(u8, text, at, sign)) |i| return try put(a, text, i, i + sign.len, "");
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
            const new = try edited(
                a,
                random,
                small[random.uintLessThan(usize, small.len)],
                text[in[0]..in[1]],
                "",
            ) orelse return null;
            return try put(a, text, in[0], in[1], new);
        },
        .statement => {
            const in = bodyFrom(text, at) orelse return null;
            // Another number in one that is there.
            if (random.boolean()) {
                if (mem.findPos(u8, text, at, "_blaze = 1u32")) |i| {
                    return try put(a, text, i + 9, i + 10, &.{'0' + random.uintLessThan(u8, 10)});
                }
            }
            return try put(a, text, in[0], in[0], statements[random.uintLessThan(usize, statements.len)]);
        },
        .item => {
            const to = itemFrom(text, at) orelse return null;
            // Few names, so that one is there twice now and then, and calls find one often.
            const name, const other = .{ random.uintLessThan(u32, 40), random.uintLessThan(u32, 40) };
            return try put(a, text, to, to, try switch (random.uintLessThan(u8, 9)) {
                0, 1 => fmt.allocPrint(a, "fn blaze_item_{d}() -> u32 {{ {d} }}\n", .{ name, other }),
                2 => fmt.allocPrint(a, "/// Said.\npub fn blaze_item_{d}() -> u32 {{ blaze_item_{d}() }}\n", .{
                    name,
                    other,
                }),
                3 => fmt.allocPrint(
                    a,
                    "pub(crate) fn blaze_item_{d}() -> u32 {{ let f = |x: u32| x + crate::blaze_item_{d}(); f(1) }}\n",
                    .{ name, other },
                ),
                4 => fmt.allocPrint(
                    a,
                    "const fn blaze_item_{d}<T: Copy, const N: usize>(x: T) -> [T; N] {{ [x; N] }}\n",
                    .{name},
                ),
                // Right only in an impl.
                5 => fmt.allocPrint(a, "pub fn blaze_item_{d}(&self) -> u32 {{ {d} }}\n", .{ name, other }),
                6 => fmt.allocPrint(a, "fn blaze_item_{d}(&self) -> u32 {{ self.blaze_item_{d}() }}\n", .{
                    name,
                    other,
                }),
                7 => fmt.allocPrint(
                    a,
                    "fn blaze_item_{d}<'q>(&'q self) -> &'q Self {{ let _ = Self::blaze_item_{d}; self }}\n",
                    .{ name, other },
                ),
                else => fmt.allocPrint(a, "fn blaze_item_{d}(x: &str) -> u32 {{ x }}\n", .{name}),
            });
        },
        .undo => return if (mem.eql(u8, text, first)) null else first,
        // Without a dependency, a feature, or a word that the format needs.
        .manifest => {
            if (!mem.eql(u8, text, first)) return first;
            const line = (mem.findScalarPos(u8, text, at, '\n') orelse return null) + 1;
            return try put(a, text, line, mem.findScalarPos(u8, text, line, '\n') orelse text.len, "");
        },
    }
}

test "ladder edits exhaust the budget even when every attempt fails" {
    const t = std.testing;
    const last = std.math.maxInt(u64);
    try t.expectError(error.NoEditAttempts, Plan.init(1, 0));
    try t.expectError(error.EditSeedOverflow, Plan.init(last, most + 1));
    var plan = try Plan.init(last - 1, most + 1);
    var attempts: usize = 0;
    for ([_]Batch{ .{ .seed = last - 1, .attempts = most }, .{ .seed = last, .attempts = 1 } }) |want| {
        const batch = plan.next().?;
        try t.expectEqual(want, batch);
        var prng: Random.DefaultPrng = .init(batch.seed);
        for (0..batch.attempts) |_| {
            attempts += 1;
            try t.expectEqual(null, try edited(t.allocator, prng.random(), .undo, "unchanged", "unchanged"));
        }
    }
    try t.expectEqual(most + 1, attempts);
    try t.expect(plan.next() == null);
    var exact = try Plan.init(last, most);
    try t.expectEqual(most, exact.next().?.attempts);
    try t.expect(exact.next() == null);
}

test "ladder edits draw from ordered pools even if one kind is absent" {
    const t = std.testing;
    const source = struct {
        fn of(file: S, manifest: bool) Source {
            return .{ .file = file, .manifest = manifest, .first = "", .right = "", .now = "" };
        }
    }.of;
    var sources = [_]Source{
        source("z/src/lib.rs", false), source("z/Cargo.toml", true), source("src/main.rs", false),
        source("Cargo.toml", true),
    };
    const pools = ordered(&sources);
    try t.expectEqualStrings("src/main.rs", pools.rust[0].file);
    try t.expectEqualStrings("z/src/lib.rs", pools.rust[1].file);
    try t.expectEqualStrings("Cargo.toml", pools.manifests[0].file);
    try t.expectEqualStrings("z/Cargo.toml", pools.manifests[1].file);
    try t.expectEqual(0, ordered(pools.rust).manifests.len);
    try t.expectEqual(0, ordered(pools.manifests).rust.len);
}

test "ladder edits cut whole items" {
    const t = std.testing;
    const text = "use a::b;\n    pub fn f() -> [u8; 2] {\n        g();\n    }\nimpl X for Y {}\n";
    const from = itemFrom(text, 3).?;
    try t.expectEqualStrings("    pub fn f() -> [u8; 2] {\n        g();\n    }\n", text[from..itemEnd(text, from)]);
    try t.expectEqualStrings("impl X for Y {}\n", text[itemFrom(text, from + 1).?..]);
    var prng: Random.DefaultPrng = .init(1);
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    try t.expectEqualStrings("\n        g();\n    ", text[bodyFrom(text, 0).?[0]..bodyFrom(text, 0).?[1]]);
    for (0..400) |i| {
        _ = try edited(
            arena.allocator(),
            prng.random(),
            @fromBackingInt(@as(u4, @intCast(i % std.enums.values(Edit).len))),
            text,
            "",
        );
    }
    try t.expectEqual(null, try edited(arena.allocator(), prng.random(), .word, "", ""));
}
