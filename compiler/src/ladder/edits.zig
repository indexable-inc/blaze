//! `--edits PACKAGE SECONDS [SEED]`: edits a copy of a package at random, and compares each check that starts from the
//! last one with one from nothing. The packages below it come from their image, as in `blaze check`.
//!
//! Every seed starts from the package as it was and makes the same edits again. Where the reports differ, the files
//! before and after the edit stay, and so does the seed.
const std = @import("std");
const general = @import("../fast/general.zig").general;
const check = @import("../rust/check.zig");
const reuse = @import("../rust/reuse.zig");
const files = @import("../project/files.zig");
const project = @import("../project/package.zig");
const Library = @import("../project/library.zig").Library;
const Replay = @import("../project/replay.zig").Replay;
const below = @import("../rust/paths.zig").below;
const work = @import("../fast/work_pool.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;

/// With one seed.
const most = 60;

const Edit = enum { comment, word, number, sign, remove, move, twice };
const Sum = struct { edits: usize = 0, kept: usize = 0, bodies: usize = 0, again: usize = 0, compared: usize = 0, unread: usize = 0 };

const Source = struct {
    file: S,
    first: S,
    now: S,
};

pub fn command(a: A, io: Io, args: []const S, w: *Io.Writer) !u8 {
    if (args.len < 2 or args.len > 3) {
        try w.writeAll("usage: --edits PACKAGE SECONDS [SEED]\n");
        return 2;
    }
    const seconds = try std.fmt.parseInt(u64, args[1], 10);
    var seed: u64 = if (args.len == 3) try std.fmt.parseInt(u64, args[2], 10) else 1;
    const lease = try work.acquirePool(io, 4);
    defer lease.release();
    const given = try Io.Dir.cwd().realPathFileAlloc(io, args[0], a);
    const top = try std.fs.path.join(a, &.{ try files.corpus(a), "..", "edits", try std.fmt.allocPrint(a, "{s}-{d}", .{ std.fs.path.basename(given), seed }) });
    try Io.Dir.cwd().deleteTree(io, top);
    try copy(a, io, given, top);
    const dir = try Io.Dir.cwd().realPathFileAlloc(io, top, a);
    var lib = try Library.load(a, general, io, .{}, lease.pool);
    var run: Run = .{ .io = io, .dir = dir, .lib = &lib, .pool = lease.pool };

    // It leaves the dependencies in `lib`, for all others.
    var witness: files.Witness = .{ .a = a, .io = io };
    var past: reuse.Past = .{ .key = key };
    const first = try run.once(a, &witness, &past);
    try w.print("{s}: {d} bodies, {d} faults, {s}\n", .{ given, first.bodies, first.faults, if (past.left == null) "NOT KEPT: nothing to compare" else "kept" });
    try w.flush();
    if (past.left == null) {
        try w.writeAll(first.report);
        return 2;
    }
    var sources: std.ArrayList(Source) = .empty;
    for (witness.files.keys(), witness.files.values()) |file, is| if (is != null and std.mem.endsWith(u8, file, ".rs") and below(dir, file) != null) {
        const bytes = try Io.Dir.cwd().readFileAlloc(io, file, a, .limited(16 << 20));
        try sources.append(a, .{ .file = file, .first = bytes, .now = bytes });
    };
    if (sources.items.len == 0) return error.NoSources;

    const start = Io.Clock.awake.now(io).nanoseconds;
    var sums: [std.enums.values(Edit).len]Sum = @splat(.{});
    var different: usize = 0;
    // Both are of this seed.
    var texts: std.heap.ArenaAllocator = .init(general);
    defer texts.deinit();
    var held: [2]std.heap.ArenaAllocator = .{ .init(general), .init(general) };
    defer for (&held) |*h| h.deinit();
    var which: usize = 0;
    while ((Io.Clock.awake.now(io).nanoseconds - start) < seconds * std.time.ns_per_s) : (seed += 1) {
        for (sources.items) |*s| try run.write(s, s.first);
        _ = texts.reset(.retain_capacity);
        var prng: std.Random.DefaultPrng = .init(seed);
        const random = prng.random();
        var before: []align(16) const u8 = &.{};
        var made: usize = 0;
        while (made < most and (Io.Clock.awake.now(io).nanoseconds - start) < seconds * std.time.ns_per_s) : (made += 1) {
            var arena: std.heap.ArenaAllocator = .init(general);
            defer arena.deinit();
            const m = arena.allocator();
            const s = &sources.items[random.uintLessThan(usize, sources.items.len)];
            const old = s.now;
            const kind = random.enumValue(Edit);
            // The first check of a seed is of the package as it was.
            if (made != 0) try run.write(s, try edited(texts.allocator(), random, kind, old) orelse continue);
            run.whole = made == 0;
            const whole = try run.once(m, null, null);
            var from: reuse.Past = .{ .key = key, .bytes = before };
            const again = try run.once(m, null, &from);
            if (!std.mem.eql(u8, whole.report, again.report)) {
                different += 1;
                const out = try std.fmt.allocPrint(m, "{s}-difference-{d}-{d}", .{ dir, seed, made });
                try Io.Dir.cwd().createDirPath(io, out);
                for ([_]struct { S, S }{ .{ "before.rs", old }, .{ "after.rs", s.now }, .{ "whole.txt", whole.report }, .{ "again.txt", again.report } }) |f|
                    try Io.Dir.cwd().writeFile(io, .{ .sub_path = try std.fs.path.join(m, &.{ out, f[0] }), .data = f[1] });
                try copy(m, io, dir, try std.fs.path.join(m, &.{ out, "package" }));
                try w.print("DIFFERENT: seed {d}, edit {d} ({t}) of {s}: {s}\n", .{ seed, made, kind, s.file, out });
                try w.flush();
                break;
            }
            const sum = &sums[@backingInt(kind)];
            if (made != 0) sum.edits += 1;
            sum.unread += @intFromBool(whole.unread);
            if (from.left) |new| {
                if (made != 0) {
                    sum.kept += 1;
                    sum.bodies += whole.asked;
                    sum.again += from.counts.asked[2];
                    sum.compared += from.counts.compared;
                }
                which = 1 - which;
                _ = held[which].reset(.retain_capacity);
                const to = try held[which].allocator().alignedAlloc(u8, .@"16", new.len);
                @memcpy(to, new);
                before = to;
            } else if (random.uintLessThan(u8, 4) != 0) {
                // Without its names a program is not checked further, so most of these are taken back.
                try run.write(s, old);
            }
        }
        try w.print("seed {d}: {d} edits, {d} s\n", .{ seed, made, @divTrunc(Io.Clock.awake.now(io).nanoseconds - start, std.time.ns_per_s) });
        try w.flush();
    }
    for (std.enums.values(Edit), sums) |kind, s| try w.print("{t}: {d} edits, {d} not readable, {d} with names; {d} bodies, {d} checked again, {d} answers compared\n", .{ kind, s.edits, s.unread, s.kept, s.bodies, s.again, s.compared });
    try w.print("{d} differences\n", .{different});
    return if (different == 0) 0 else 1;
}

/// All that is not in the package stays the same here.
const key: reuse.Key = @splat(7);

const Run = struct {
    io: Io,
    dir: S,
    lib: *Library,
    pool: *work.WorkPool,
    /// No edit yet.
    whole: bool = true,

    const Found = struct { report: S, bodies: usize, asked: usize, faults: usize, unread: bool = false };

    fn write(r: *const Run, s: *Source, text: S) !void {
        try Io.Dir.cwd().writeFile(r.io, .{ .sub_path = s.file, .data = text });
        s.now = text;
    }

    /// Reads the package and checks its own crates.
    fn once(r: *Run, a: A, witness: ?*files.Witness, past: ?*reuse.Past) !Found {
        var cache = try project.registry(a, r.io);
        var replay = try Replay.open(a, r.io, try files.corpus(a), null);
        defer if (replay) |*x| x.close();
        const o: project.Options = .{ .dir = r.dir, .backing = general, .goal = .targets, .pool = r.pool, .kept = .{ .library = r.lib, .published = cache.src_dir } };
        const ready: project.Ready = try .of(a, &cache, if (replay) |*x| .{ .stored = x } else null, o);
        // A file that is no Rust any more can end the reading. The package as it was has to open.
        var p = ready.open(a, r.lib, r.io, o, witness) catch |err| {
            if (err == error.OutOfMemory or r.whole) return err;
            return .{ .report = @errorName(err), .bodies = 0, .asked = 0, .faults = 1, .unread = true };
        };
        defer p.release();
        var db = try p.front.queries(@intCast(r.pool.threadCount()));
        var roots: std.ArrayList(check.Root) = .empty;
        for (try p.crates(a), try p.made(a)) |root, crate| {
            var own = root;
            own.known = for (p.plan.units, p.plan.built) |unit, built| {
                if (built == crate) break !std.mem.eql(u8, unit.package.dir, r.dir) and below(r.dir, unit.package.dir) == null;
            } else return error.CrateWithoutUnit;
            try roots.append(a, own);
        }
        const found = try check.program(a, general, &db, roots.items, .{ .pool = r.pool }, past, .flow);
        var lines: std.ArrayList(S) = .empty;
        for (found.faults) |f| {
            const spot = if (f.at) |x| try x.crate.find(x.place, x.token) else null;
            try lines.append(a, try std.fmt.allocPrint(a, "{s}:{d} {t} {t} {any} {s} {s} {s} {any}\n", .{ if (spot) |x| x.file else "", if (spot) |x| x.offset else 0, f.cause, f.state, f.codes, f.reason, f.left, f.right, f.certain }));
        }
        // Lanes report in the order in which they came to it.
        std.mem.sort(S, lines.items, {}, struct {
            fn before(_: void, x: S, y: S) bool {
                return std.mem.order(u8, x, y) == .lt;
            }
        }.before);
        try lines.append(a, try std.fmt.allocPrint(a, "{d} of {d} right, clean {any}\n", .{ found.checked, found.bodies, found.clean }));
        var asked: usize = found.bodies;
        for (roots.items) |root| if (root.known) for (root.crate.rows.items(.kind), 0..) |k, i| {
            asked -= @intFromBool(check.hasBody(root.crate, try .init(root.crate.options.id, @intCast(i)), k));
        };
        return .{ .report = try std.mem.concat(a, u8, lines.items), .bodies = found.bodies, .asked = asked, .faults = found.faults.len };
    }
};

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

/// Null where the file has nothing to edit in this way.
fn edited(a: A, random: std.Random, kind: Edit, text: S) !?S {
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
    for (0..200) |i| _ = try edited(arena.allocator(), prng.random(), @fromBackingInt(@as(u3, @intCast(i % 7))), text);
    try t.expectEqual(null, try edited(arena.allocator(), prng.random(), .word, ""));
}
