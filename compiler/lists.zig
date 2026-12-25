//! Rules that need only the source, so `zig build check` runs them. Usage: lists SRC [--write]
//! Two lists that a merge makes stale:
//! - `suites` import every file with a named test: Zig collects a file's tests only once something
//!   analysed imports it. Each file is in the first suite that may hold it, and each suite takes in the one before.
//! - `Gap` in `src/rust/state.zig` names every `Gap*` and `Unsupported*` error that `src/rust` raises.
//! That `rust/mono/refusals.zig` says of each error of the evaluator whose fault it is.
//! And where `extern` may stand:
//! - `src/fast/os_fast.zig` declares every function of an operating system.
//! - A `blaze_*` stub has its code in file-scope `asm`, which Zig's own code generator for x86-64
//!   leaves out without a word. Only the ARM stubs in `arm_stubs` may be written so; any other is a
//!   `callconv(.naked)` function, whose name cannot exist without its code.
//! And nothing starts rustup, whose `rustc` loads a missing toolchain from the network: `toolchain` in
//! `src/rust/rustc.zig` and `dev rustc` give the pinned one by path.
const std = @import("std");
const debug = std.debug;
const mem = std.mem;
const Allocator = std.mem.Allocator;
const Names = std.array_hash_map.String(void);

const arm_stubs = std.StaticStringMap(void).initComptime(.{
    .{"blaze_sfi_enter"},  .{"blaze_batch_call"}, .{"blaze_test_try_call"}, .{"blaze_test_longjmp"},
    .{"blaze_lazy_enter"}, .{"blaze_slot_enter"}, .{"blaze_slot_call3"},
});

/// `bench_tests.zig` owns these.
const benches = [_][]const u8{ "accel/", "codegen/sfi/", "bench_tests.zig" };

/// Smallest first. `layers.zig` keeps what a suite compiles out of the parts above it.
const suites = [_]struct { file: []const u8, holds: []const u8 }{
    .{ .file = "ir_tests.zig", .holds = "ir/" },
    .{ .file = "codegen_tests.zig", .holds = "codegen/" },
    .{ .file = "all_tests.zig", .holds = "" },
};

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);
    if (args.len < 2) return error.MissingSourceDirectory;
    const write = args.len > 2 and mem.eql(u8, args[2], "--write");
    var dir = try std.Io.Dir.cwd().openDir(io, args[1], .{ .iterate = true });
    defer dir.close(io);
    var tests: [suites.len]Names = @splat(.empty);
    var gaps: Names = .empty;
    var misplaced = false;
    const refusals = try dir.readFileAlloc(io, "rust/mono/refusals.zig", a, .unlimited);
    var walk = try dir.walk(a);
    while (try walk.next(io)) |file| {
        if (file.kind != .file) continue;
        if (!mem.endsWith(u8, file.basename, ".zig")) continue;
        const path = try a.dupe(u8, file.path);
        mem.replaceScalar(u8, path, '\\', '/');
        const text = try dir.readFileAlloc(io, file.path, a, .unlimited);
        misplaced = try externs(a, path, text) or misplaced;
        // It keeps the words for the keys of its answers, and starts the program by path.
        if (!mem.eql(u8, path, "rust/rustc.zig")) misplaced = rustup(path, text) or misplaced;
        if (mem.startsWith(u8, path, "rust/")) try raised(a, &gaps, text);
        if (!mem.endsWith(u8, path, "test.zig") and
            (mem.startsWith(u8, path, "rust/code/") or mem.eql(u8, path, "rust/mono/mod.zig")))
        {
            misplaced = unclassed(path, text, refusals) or misplaced;
        }
        const bench = for (benches) |prefix| {
            if (mem.startsWith(u8, path, prefix)) break true;
        } else false;
        if (bench or !named(text)) continue;
        const suite = for (suites, 0..) |suite, i| {
            if (mem.startsWith(u8, path, suite.holds)) break i;
        } else unreachable;
        try tests[suite].put(a, try line(a, path), {});
    }
    var stale = false;
    for (suites, &tests, 0..) |suite, *held, i| {
        if (i > 0) try held.put(a, try line(a, suites[i - 1].file), {});
        stale = try list(a, io, dir, write, suite.file, "comptime {\n", held) or stale;
    }
    stale = try list(a, io, dir, write, "rust/state.zig", "Gap = error{\n", &gaps) or stale;
    if (stale and !write) {
        debug.print("lists: run `zig run lists.zig -- src --write` in compiler/\n", .{});
        std.process.exit(1);
    }
    if (misplaced) std.process.exit(1);
}

/// True when the file has a test with a name, which is a string or what it documents.
fn named(text: []const u8) bool {
    var lines = mem.splitScalar(u8, text, '\n');
    while (lines.next()) |row| {
        if (mem.startsWith(u8, row, "test ") and !mem.startsWith(u8, row, "test {")) return true;
    }
    return false;
}

test named {
    const t = std.testing;
    try t.expect(named("test \"on the first line\" {}"));
    try t.expect(named("const x = 1;\ntest x {}"));
    try t.expect(!named("test {\n    _ = 1;\n}"));
    try t.expect(!named("    test \"in a string or a body\""));
}

fn line(a: Allocator, path: []const u8) ![]const u8 {
    return std.fmt.allocPrint(a, "    _ = @import(\"{s}\");\n", .{path});
}

/// True when a command in the file starts with a name that is rustup's.
fn rustup(path: []const u8, text: []const u8) bool {
    for ([_][]const u8{
        "&.{ \"rustc\"", "[\"rustc\"", "rustc +nightly", "&.{ \"rustdoc\"", "[\"rustdoc\"",
        "&.{ \"cargo\"", "[\"cargo\"", "&.{ \"rustup\"", "[\"rustup\"",
    }) |start| {
        if (mem.find(u8, text, start) == null) continue;
        debug.print("lists: src/{s} starts rustup with `{s}`: use `dev rustc`, or `toolchain` of rust/rustc.zig\n", .{
            path,
            start,
        });
        return true;
    }
    return false;
}

/// True when the file declares an `extern` function or variable that belongs elsewhere.
fn externs(a: Allocator, path: []const u8, text: []const u8) !bool {
    if (mem.eql(u8, path, "fast/os_fast.zig") or mem.find(u8, text, "extern") == null) return false;
    var bad = false;
    var tokens = std.zig.Tokenizer.init(try a.dupeSentinel(u8, text, 0));
    while (true) {
        const token = tokens.next();
        if (token.tag == .eof) return bad;
        if (token.tag != .keyword_extern) continue;
        var kind = tokens.next();
        if (kind.tag == .string_literal) kind = tokens.next();
        if (kind.tag != .keyword_fn and kind.tag != .keyword_var) continue;
        const loc = tokens.next().loc;
        const name = text[loc.start..loc.end];
        if (arm_stubs.has(name)) continue;
        bad = true;
        const cure = if (mem.startsWith(u8, name, "blaze_"))
            "write it as a callconv(.naked) function"
        else
            "move it to fast/os_fast.zig";
        debug.print("lists: src/{s} declares extern {s}: {s}\n", .{ path, name, cure });
    }
}

/// True when the file raises an error that the evaluator's table does not have.
fn unclassed(path: []const u8, text: []const u8, table: []const u8) bool {
    var bad = false;
    var rest = text;
    while (nextError(&rest)) |name| {
        if (name.len == 0 or
            !std.ascii.isUpper(name[0]) or
            mem.startsWith(u8, name, "Gap") or
            mem.eql(u8, name, "OutOfMemory"))
        {
            continue;
        }
        var from: usize = 0;
        const known = while (mem.findPos(u8, table, from, name)) |at| {
            from = at + name.len;
            if (table[at - 1] == ' ' and table[from] == ',') break true;
        } else false;
        if (known) continue;
        bad = true;
        debug.print("lists: src/{s} raises error.{s}: list it in `Program` or `Ours` of rust/mono/refusals.zig\n", .{
            path,
            name,
        });
    }
    return bad;
}

/// The next `error.Name` of the text, which then starts behind it.
fn nextError(rest: *[]const u8) ?[]const u8 {
    const at = mem.find(u8, rest.*, "error.") orelse return null;
    const text = rest.*[at + "error.".len ..];
    const end = for (text, 0..) |c, i| {
        if (!std.ascii.isAlphanumeric(c)) break i;
    } else text.len;
    rest.* = text[end..];
    return text[0..end];
}

fn raised(a: Allocator, gaps: *Names, text: []const u8) !void {
    var rest = text;
    while (nextError(&rest)) |name| {
        if (!mem.startsWith(u8, name, "Gap") and !mem.startsWith(u8, name, "Unsupported")) continue;
        try gaps.put(a, try std.fmt.allocPrint(a, "    {s},\n", .{name}), {});
    }
}

/// The lines between `open` and the next line that starts with `}`, sorted. True when they differ.
fn list(
    a: Allocator,
    io: std.Io,
    dir: std.Io.Dir,
    write: bool,
    path: []const u8,
    open: []const u8,
    want: *Names,
) !bool {
    const text = try dir.readFileAlloc(io, path, a, .unlimited);
    const from = (mem.find(u8, text, open) orelse return error.ListNotFound) + open.len;
    const to = (mem.findPos(u8, text, from, "\n}") orelse return error.ListNotFound) + 1;
    mem.sortUnstable([]const u8, want.keys(), {}, struct {
        fn less(_: void, x: []const u8, y: []const u8) bool {
            return mem.lessThan(u8, x, y);
        }
    }.less);
    try want.reIndex(a);
    const now = text[from..to];
    const lines = try mem.concat(a, u8, want.keys());
    if (mem.eql(u8, now, lines)) return false;
    if (write) {
        try dir.writeFile(io, .{
            .sub_path = path,
            .data = try mem.concat(a, u8, &.{ text[0..from], lines, text[to..] }),
        });
        return true;
    }
    for (want.keys()) |wanted| {
        if (mem.find(u8, now, wanted) == null) debug.print("lists: src/{s} lacks {s}", .{ path, wanted[4..] });
    }
    var it = mem.splitScalar(u8, now, '\n');
    while (it.next()) |held| {
        if (held.len > 4 and mem.find(u8, lines, held) == null) {
            debug.print("lists: src/{s} has a stale {s}\n", .{ path, held[4..] });
        }
    }
    return true;
}
