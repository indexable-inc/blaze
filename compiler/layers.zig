//! Fails when a part of the compiler imports a part above it or reaches past another part's door, or a line keeps the
//! address of a list element while a call can move the list (`stale`). Usage: layers SRC
const std = @import("std");
const S = []const u8;
const debug = std.debug;
const mem = std.mem;

const rust_base = "rust/base";
const rust_syntax = "rust/syntax";
const rust_session = "rust/session";
const top = "main";

/// Lowest first: folders of `src`, and those of `src/rust` one by one. A part may import itself and
/// any part before it. A test that needs two parts lives in the higher one, or in `backend_tests`.
const order = [_]S{
    // The system, threads and hashes.
    "fast",       "accel",         "store",
    // The programs of build scripts.
    "base",
    // From SSA to machine code.
          "ir",            "codegen",
    // From source to SSA.
    rust_base,    rust_syntax,     "rust/package",
    "rust/names", "rust/types",    "rust/layout",
    "rust/items", "rust/body",     "rust/flow",
    "rust/code",  "rust/mono",     "rust/host",
    rust_session, "rust/world",    "rust/root",
    "rust/tests",
    // Whole projects and the commands over them.
    "deploy",        "merge",
    "project",    "ladder",        "know",
    "cli",        "backend_tests", top,
};
/// Files beside the folders.
const single = std.StaticStringMap(S).initComptime(.{
    .{ "all_tests.zig", top },
    .{ "bench_tests.zig", top },
    .{ "base/laws.zig", "base" },
    .{ "cas.zig", "store" },
    .{ "codegen_tests.zig", "codegen" },
    .{ "cpu_features.zig", "fast" },
    .{ "dev_lexer.zig", rust_syntax },
    .{ "generated.zig", "backend_tests" },
    .{ "host_tool_main.zig", top },
    .{ "ir_tests.zig", "ir" },
    .{ "lab_main.zig", top },
    .{ "ladder_main.zig", top },
    .{ "live_host_test.zig", top },
    .{ "macro_host_main.zig", top },
    .{ "main.zig", top },
    .{ "project_io_test.zig", top },
    .{ "windows_worker_main.zig", top },
    .{ "rust/check.zig", rust_session },
    .{ "rust/compile.zig", rust_session },
    .{ "rust/edition.zig", rust_base },
    .{ "rust/effect.zig", rust_base },
    .{ "rust/facts.zig", rust_session },
    .{ "rust/front.zig", "rust/host" },
    .{ "rust/generated_errors.zig", "rust/tests" },
    .{ "rust/ids.zig", rust_base },
    .{ "rust/intern.zig", rust_base },
    .{ "rust/kept.zig", rust_session },
    .{ "rust/live_source.zig", rust_syntax },
    .{ "rust/map.zig", rust_base },
    .{ "rust/mod.zig", "rust/root" },
    .{ "rust/names/modules.zig", rust_syntax },
    .{ "rust/nesting.zig", rust_base },
    .{ "rust/paths.zig", rust_base },
    .{ "rust/probe.zig", rust_session },
    .{ "rust/recursion.zig", rust_base },
    .{ "rust/reuse.zig", rust_session },
    .{ "rust/rustc.zig", rust_session },
    .{ "rust/scratch.zig", rust_base },
    .{ "rust/session.zig", rust_session },
    .{ "rust/state.zig", rust_base },
    .{ "rust/symbols.zig", rust_syntax },
});

/// A folder and the one file in it, or beside it, that the rest may import. That file says what the folder offers.
const Door = struct { inside: S, door: S };
const doors = [_]Door{
    .{ .inside = "ir/ssa/", .door = "ir/ssa/mod.zig" },
    .{ .inside = "ir/opt/", .door = "ir/opt.zig" },
};

/// The door that `from` goes past when it imports `to`. The lists of tests name every file that has some.
fn past(from: S, to: S) ?S {
    if (single.has(from) and mem.endsWith(u8, from, "_tests.zig")) return null;
    for (doors) |d| {
        if (!mem.startsWith(u8, to, d.inside) or mem.startsWith(u8, from, d.inside)) continue;
        if (!mem.eql(u8, from, d.door) and !mem.eql(u8, to, d.door)) return d.door;
    }
    return null;
}

test past {
    const t = std.testing;
    try t.expectEqualStrings("ir/opt.zig", past("codegen/native.zig", "ir/opt/driver.zig").?);
    try t.expectEqualStrings("ir/ssa/mod.zig", past("ir/opt/driver.zig", "ir/ssa/dom.zig").?);
    try t.expect(past("codegen/native.zig", "ir/opt.zig") == null);
    try t.expect(past("ir/opt.zig", "ir/opt/driver.zig") == null);
    try t.expect(past("ir/opt/pass.zig", "ir/opt/driver.zig") == null);
    try t.expect(past("ir_tests.zig", "ir/opt/driver.zig") == null);
}

fn rank(path: S) ?usize {
    const name = single.get(path) orelse name: {
        const inner: usize = if (mem.startsWith(u8, path, "rust/")) 5 else 0;
        break :name path[0 .. mem.indexOfScalarPos(u8, path, inner, '/') orelse return null];
    };
    for (order, 0..) |o, i| if (mem.eql(u8, o, name)) return i;
    return null;
}

/// Zig takes the address on the left of `=` before it runs the right side. When that side makes the
/// list grow, the value goes to the memory that the list has left, and nothing reports it.
fn stale(line: S) bool {
    const at = mem.indexOf(u8, line, " = ") orelse return false;
    const target = mem.trim(u8, line[0..at], " ");
    if (mem.indexOfScalar(u8, target, ' ') != null or mem.indexOf(u8, target, ".items[") == null) return false;
    // A word of its own: `entry ` ends in the same letters.
    var words = mem.tokenizeAny(u8, line[at..], " (){}[],.;=!");
    while (words.next()) |word| if (mem.eql(u8, word, "try")) return true;
    return false;
}

test stale {
    const t = std.testing;
    try t.expect(stale("    u.exprs.items[id].value = try u.node(x);"));
    try t.expect(!stale("    const v = u.exprs.items[try u.at(x)];"));
    try t.expect(!stale("    u.exprs.items[id].value = made;"));
    try t.expect(!stale("    b.blocks.items[i].terminator = .{ .goto = entry };"));
    try t.expect(stale("    b.blocks.items[i].terminator = .{ .goto = (try b.add()) };"));
}

pub fn main(init: std.process.Init) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);
    if (args.len != 2) return error.Usage;
    var dir = try std.Io.Dir.cwd().openDir(io, args[1], .{ .iterate = true });
    defer dir.close(io);

    var bad = false;
    var walk = try dir.walk(a);
    while (try walk.next(io)) |entry| {
        if (entry.kind != .file or !mem.endsWith(u8, entry.path, ".zig")) continue;
        const path = try a.dupe(u8, entry.path);
        mem.replaceScalar(u8, path, '\\', '/');
        const from = rank(path) orelse {
            debug.print("layers: src/{s} has no place in the order: add it to layers.zig\n", .{path});
            bad = true;
            continue;
        };
        const text = try dir.readFileAlloc(io, entry.path, a, .limited(16 << 20));
        var lines = mem.splitScalar(u8, text, '\n');
        while (lines.next()) |line| {
            const code = mem.trimStart(u8, line, " ");
            if (mem.startsWith(u8, code, "//") or mem.startsWith(u8, code, "\\\\")) continue;
            if (stale(line)) {
                debug.print(
                    "layers: src/{s} keeps an element's address while a call can move its list: put the value in a constant first: {s}\n",
                    .{ path, code },
                );
                bad = true;
            }
            var rest = line;
            while (mem.indexOf(u8, rest, "@import(\"")) |at| {
                rest = rest[at + 9 ..];
                const name = rest[0 .. mem.indexOfScalar(u8, rest, '"') orelse break];
                if (!mem.endsWith(u8, name, ".zig")) continue;
                const full = try std.fs.path.resolvePosix(a, &.{ "/", std.fs.path.dirnamePosix(path) orelse "", name });
                if (past(path, full[1..])) |door| {
                    debug.print("layers: src/{s} imports {s}: import {s}, and let it offer what is missing\n", .{
                        path,
                        full[1..],
                        door,
                    });
                    bad = true;
                }
                // A target without a place is reported as a file, or does not compile.
                const to = rank(full[1..]) orelse continue;
                if (to <= from) continue;
                debug.print(
                    "layers: src/{s} ({s}) imports {s}, a part above its own: move the code down, pass it in, or move the test up\n",
                    .{ path, order[from], full[1..] },
                );
                bad = true;
            }
        }
    }
    return @intFromBool(bad);
}
