//! `dev tidy`: what `zig fmt` leaves to taste, decided. Everything it writes passes `zig fmt --check`.
const std = @import("std");
const r = @import("run.zig");
const tidy_layout = @import("tidy_layout.zig");
const tidy_comments = @import("tidy_comments.zig");
const edits = @import("tidy_edits.zig");
const names = @import("tidy_names.zig");
const flow = @import("tidy_flow.zig");
const strings = @import("tidy_strings.zig");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const mem = std.mem;
const heap = std.heap;
const testing = std.testing;
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev tidy [--check] [FILE|DIR...]   Lay out Zig and give one name to one thing: lines of 120 columns, `mem.eql` for
    \\                              a path that repeats, no `else` after a `return`. Default: compiler/. What it writes
    \\                              passes `zig fmt`. --check: write nothing, name each file that would change, and fail.
    \\dev tidy --strings [FILE|DIR...]   The strings that a file says 4 times or more outside of tests: COUNT FILE TEXT
    \\dev tidy --name PLAN            Name them: lines of FILE, TAB, NAME, TAB, the string with its quotes. The const goes
    \\                              to the top of the file, or is the one that stands there.
    \\  To bring a branch over a commit that tidied: merge its parent, run `dev tidy`, commit, then merge the commit
    \\  itself with `-X ours` and run `dev tidy` again.
    \\
;

const threads_max = 8;

/// What became of one file.
const Outcome = union(enum) { same, changed: S, failed: anyerror };

const Work = struct {
    io: Io,
    paths: []const S,
    outcomes: []Outcome,
    next: std.atomic.Value(usize) = .init(0),

    fn drain(w: *Work) void {
        // Ends: each turn takes one path.
        while (true) {
            const i = w.next.fetchAdd(1, .monotonic);
            if (i >= w.paths.len) return;
            w.outcomes[i] = one(w.io, w.paths[i]) catch |err| .{ .failed = err };
        }
    }

    fn one(io: Io, path: S) !Outcome {
        var arena: heap.ArenaAllocator = .init(heap.page_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const source = try Io.Dir.cwd().readFileAllocOptions(io, path, a, .unlimited, .of(u8), 0);
        const out = try tidied(a, source);
        return if (mem.eql(u8, source, out)) .same else .{ .changed = try heap.page_allocator.dupe(u8, out) };
    }
};

/// In this order: a name makes lines short, and only then is it known which lines are too long.
const passes = [_]*const fn (*edits.Edits, edits.File) anyerror!void{
    flow.flow,    tidy_layout.nests, names.imports, names.standard, names.bytes,
    names.unused, flow.spaces,
};
/// Each round undoes one level of nesting.
const rounds_max = 100;

fn tidied(a: Allocator, given: [:0]const u8) ![:0]const u8 {
    var source = given;
    // What one pass writes can be work for one before it.
    for (0..rounds_max) |_| {
        const before = source;
        for (passes) |pass| {
            for (0..rounds_max) |_| {
                var e: edits.Edits = .{ .a = a };
                try pass(&e, try .parse(a, source));
                if (e.list.items.len == 0) break;
                source = try edits.render(a, try e.apply(source));
            } else return error.PassDoesNotSettle;
        }
        const out = try tidy_comments.wrap(a, try tidy_layout.layout(a, source));
        if (!std.meta.eql(tidy_layout.meaning(source), tidy_layout.meaning(out))) return error.LayoutChangedTokens;
        if (mem.eql(u8, before, out)) return out;
        source = out;
    }
    return error.TidyDoesNotSettle;
}

fn isSource(path: S) bool {
    return mem.endsWith(u8, path, ".zig");
}

fn collect(d: *Dev, paths: *std.ArrayList(S), name: S) !void {
    if (isSource(name)) return paths.append(d.a, name);
    var dir = try Io.Dir.cwd().openDir(d.io, name, .{ .iterate = true });
    defer dir.close(d.io);
    var walk = try dir.walkSelectively(d.a);
    while (try walk.next(d.io)) |entry| switch (entry.kind) {
        .directory => if (entry.basename[0] != '.' and !mem.startsWith(u8, entry.basename, "zig-")) {
            try walk.enter(d.io, entry);
        },
        .file => if (isSource(entry.basename)) try paths.append(d.a, try std.fs.path.join(d.a, &.{ name, entry.path })),
        else => {},
    };
}

fn byName(_: void, x: S, y: S) bool {
    return mem.lessThan(u8, x, y);
}

fn listStrings(d: *Dev, paths: []const S) !r.Exit {
    for (paths) |path| {
        const source = try Io.Dir.cwd().readFileAllocOptions(d.io, path, d.a, .unlimited, .of(u8), 0);
        for (try strings.repeated(d.a, try .parse(d.a, source))) |x| {
            try d.say("{d}\t{s}\t{s}\n", .{ x.count, path, x.text });
        }
    }
    return .ok;
}

fn nameStrings(d: *Dev, plan: S) !r.Exit {
    var failed = false;
    var lines = mem.tokenizeScalar(u8, try d.read(plan), '\n');
    while (lines.next()) |line| {
        var parts = mem.splitScalar(u8, line, '\t');
        const path = parts.next().?;
        const name = parts.next() orelse return error.Usage;
        const literal = parts.rest();
        const source = try Io.Dir.cwd().readFileAllocOptions(d.io, path, d.a, .unlimited, .of(u8), 0);
        var e: edits.Edits = .{ .a = d.a };
        const count = strings.name(&e, try .parse(d.a, source), literal, name) catch |err| {
            try d.say("{s}: {s} for {s}: {t}\n", .{ path, name, literal, err });
            failed = true;
            continue;
        };
        try Io.Dir.cwd().writeFile(d.io, .{ .sub_path = path, .data = try e.apply(source) });
        if (count == 0) try d.say("{s}: no {s}\n", .{ path, literal });
    }
    return if (failed) .fail else .ok;
}

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len == 2 and r.eql(args[0], "--name")) return nameStrings(d, args[1]);
    var list = false;
    var check = false;
    var paths: std.ArrayList(S) = .empty;
    for (args) |arg| {
        if (r.eql(arg, "--check")) {
            check = true;
        } else if (r.eql(arg, "--strings")) {
            list = true;
        } else {
            try collect(d, &paths, arg);
        }
    }
    if (paths.items.len == 0) try collect(d, &paths, d.compiler);
    mem.sort(S, paths.items, {}, byName);

    if (list) return listStrings(d, paths.items);
    var work: Work = .{ .io = d.io, .paths = paths.items, .outcomes = try d.a.alloc(Outcome, paths.items.len) };
    var threads: [threads_max]std.Thread = undefined;
    for (&threads) |*thread| thread.* = try .spawn(.{}, Work.drain, .{&work});
    for (threads) |thread| thread.join();

    var changed: usize = 0;
    var failed: usize = 0;
    for (work.paths, work.outcomes) |path, outcome| switch (outcome) {
        .same => {},
        .failed => |err| {
            failed += 1;
            try d.say("{s}: {t}\n", .{ path, err });
        },
        .changed => |text| {
            changed += 1;
            if (check) {
                try d.say("{s}\n", .{path});
            } else {
                try Io.Dir.cwd().writeFile(d.io, .{ .sub_path = path, .data = text });
            }
        },
    };
    try d.say("{d} files, {d} {s}, {d} failed\n", .{
        paths.items.len, changed, if (check) "to tidy" else "tidied",
        failed,
    });
    return if (failed != 0 or check and changed != 0) .fail else .ok;
}

fn expectTidy(before: [:0]const u8, after: S) !void {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const out = try tidied(a, before);
    try testing.expectEqualStrings(after, out);
    // What is tidy stays as it is, also for `zig fmt`.
    try testing.expectEqualStrings(after, try tidied(a, out));
    try testing.expectEqualStrings(after, try edits.render(a, out));
}

test "a path that repeats gets the name that the standard library gives it" {
    try expectTidy(
        \\const std = @import("std");
        \\const x = .{ std.mem.eql, std.mem.find, std.mem.trim, std.mem.order, std.fmt.bufPrint };
        \\
    ,
        \\const std = @import("std");
        \\const mem = std.mem;
        \\const x = .{ mem.eql, mem.find, mem.trim, mem.order, std.fmt.bufPrint };
        \\
    );
    // The word means something else here.
    const taken =
        \\const std = @import("std");
        \\const x = .{ std.mem.eql, std.mem.find, std.mem.trim, std.mem.order };
        \\
        \\fn f(mem: u8) u8 {
        \\    return mem;
        \\}
        \\
    ;
    try expectTidy(taken, taken);
}

test "a new name goes below the first import, also under other declarations" {
    try expectTidy(
        \\pub const on = true;
        \\const std = @import("std");
        \\pub const x = .{ std.mem.eql, std.mem.find, std.mem.trim, std.mem.order };
        \\
    ,
        \\pub const on = true;
        \\const std = @import("std");
        \\const mem = std.mem;
        \\pub const x = .{ mem.eql, mem.find, mem.trim, mem.order };
        \\
    );
}

test "a long statement gets braces, and the one around it first" {
    try expectTidy(
        \\fn f() void {
        \\    for (first_long_name_of_all_the_items) |item| if (item.first_condition_to_hold and item.second_condition_to_hold) |x| { g(x, item.value); };
        \\}
        \\
    ,
        \\fn f() void {
        \\    for (first_long_name_of_all_the_items) |item| {
        \\        if (item.first_condition_to_hold and item.second_condition_to_hold) |x| {
        \\            g(x, item.value);
        \\        }
        \\    }
        \\}
        \\
    );
}

test "a loop around a block gets its own, and a short one stays on its line" {
    try expectTidy(
        \\fn f() void {
        \\    if (m.base) |b| if (b > 7) {
        \\        rex |= 0x41;
        \\    };
        \\    for (xs) |x| if (x == 0) return;
        \\    for (xs) |x| if (x) |y| if (y == 0) {
        \\        return;
        \\    };
        \\}
        \\
    ,
        \\fn f() void {
        \\    if (m.base) |b| {
        \\        if (b > 7) {
        \\            rex |= 0x41;
        \\        }
        \\    }
        \\    for (xs) |x| if (x == 0) return;
        \\    for (xs) |x| {
        \\        if (x) |y| {
        \\            if (y == 0) {
        \\                return;
        \\            }
        \\        }
        \\    }
        \\}
        \\
    );
}

test "a long call breaks in its last literal, and else one argument a line" {
    try expectTidy(
        \\const a = call(first_argument, .{ .first_field = first_value_of_all, .second_field = second_value_of_all, .third = three });
        \\const b = call(first_argument_of_the_call, second_argument_of_the_call, third_argument_of_the_call, fourth_argument_of_it);
        \\
    ,
        \\const a = call(first_argument, .{
        \\    .first_field = first_value_of_all,
        \\    .second_field = second_value_of_all,
        \\    .third = three,
        \\});
        \\const b = call(
        \\    first_argument_of_the_call,
        \\    second_argument_of_the_call,
        \\    third_argument_of_the_call,
        \\    fourth_argument_of_it,
        \\);
        \\
    );
}

test "nested conditions join, but not where one is decided while compiling" {
    try expectTidy(
        \\fn f() void {
        \\    if (a) {
        \\        if (b or c) {
        \\            g();
        \\        }
        \\    }
        \\}
        \\
    ,
        \\fn f() void {
        \\    if (a and (b or c)) {
        \\        g();
        \\    }
        \\}
        \\
    );
    const kept =
        \\fn f() void {
        \\    if (comptime a) {
        \\        if (b) {
        \\            g();
        \\        }
        \\    }
        \\}
        \\
    ;
    try expectTidy(kept, kept);
}

test "what follows a body that leaves needs no else, and a returned value no name" {
    try expectTidy(
        \\fn f() u8 {
        \\    if (a) {
        \\        return 1;
        \\    } else {
        \\        const x = g();
        \\        return x;
        \\    }
        \\}
        \\
    ,
        \\fn f() u8 {
        \\    if (a) {
        \\        return 1;
        \\    }
        \\
        \\    return g();
        \\}
        \\
    );
}

test "a counter that only its loop uses is a for, unless something else changes it" {
    try expectTidy(
        \\fn f(xs: []u8) void {
        \\    const n = xs.len;
        \\    var i: usize = 0;
        \\    while (i < n) : (i += 1) {
        \\        g(xs[i]);
        \\    }
        \\}
        \\
    ,
        \\fn f(xs: []u8) void {
        \\    const n = xs.len;
        \\    for (0..n) |i| {
        \\        g(xs[i]);
        \\    }
        \\}
        \\
    );
    const kept =
        \\fn f(xs: []u8) void {
        \\    const n = xs.len;
        \\    var i: usize = 0;
        \\    while (i < n) : (i += 1) {
        \\        i += g(xs[i]);
        \\    }
        \\}
        \\
    ;
    try expectTidy(kept, kept);
}

fn times(comptime text: S, comptime n: usize) S {
    comptime var out: S = "";
    inline for (0..n) |_| out = out ++ text;
    return out;
}

test "a long comment is filled again and a drawing is not" {
    const code = "const a = 1;\n";
    const words = comptime times(" word", 23);
    try expectTidy("//" ++ words ++ " word\n" ++ code, "//" ++ words ++ "\n// word\n" ++ code);
    const drawing = "// |" ++ comptime times("-", 130) ++ "|\n" ++ code;
    try expectTidy(drawing, drawing);
}

test "a string gets its name everywhere but in a test's name and an import" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const source =
        \\const std = @import("std");
        \\const x = .{ "word", "word", @hasDecl(y, "word") };
        \\test "word" {}
        \\
    ;
    var e: edits.Edits = .{ .a = arena.allocator() };
    try testing.expectEqual(2, try strings.name(&e, try .parse(e.a, source), "\"word\"", "word"));
    try testing.expectEqualStrings(
        \\const std = @import("std");
        \\
        \\const word = "word";
        \\const x = .{ word, word, @hasDecl(y, "word") };
        \\test "word" {}
        \\
    , try e.apply(source));
}
