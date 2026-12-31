//! BLAZE_JOBS=4 zig test tools/session.zig after zig build user
const std = @import("std");
const t = std.testing;
const io = t.io;
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;
const debug = std.debug;
const fmt = std.fmt;
const heap = std.heap;
const json = std.json;
const mem = std.mem;
const process = std.process;
const exe = "zig-out/bin/blaze-user";
const Part = struct { kind: S, length: usize };
const Header = struct { id: usize, status: u8, parts: [2]Part };

fn ask(a: A, input: Io.File, r: *Io.Reader, i: usize, question: S, args: []const S) !Header {
    const bytes = try json.Stringify.valueAlloc(a, .{ .id = i, .question = question, .args = args }, .{});
    var size: [4]u8 = undefined;
    mem.writeInt(u32, &size, @intCast(bytes.len), .little);
    try input.writeStreamingAll(io, &size);
    try input.writeStreamingAll(io, bytes);
    const n = mem.readInt(u32, try r.takeArray(4), .little);
    try t.expect(n <= r.buffer.len);
    const h = try json.parseFromSliceLeaky(Header, a, try r.take(n), .{});
    try t.expectEqual(i, h.id);
    return h;
}

fn compare(a: A, input: Io.File, r: *Io.Reader, i: usize, question: S, args: []const S) !void {
    const h = try ask(a, input, r, i, question, args);
    const fresh = try process.run(a, io, .{ .argv = try mem.concat(a, S, &.{ &.{ exe, question }, args }) });
    try t.expectEqual(fresh.term.exited, h.status);
    if (i / 2 % 10 != 6) try t.expectEqual(0, h.status);
    for (h.parts, [_]S{ "stdout", "stderr" }, [_]S{ fresh.stdout, fresh.stderr }) |part, kind, want| {
        try t.expectEqualStrings(kind, part.kind);
        const got = try a.alloc(u8, part.length);
        try r.readSliceAll(got);
        try t.expectEqualSlices(u8, want, got);
    }
}

// Clean pages from library images can enter and leave RSS under system pressure.
fn footprint(a: A, pid: std.posix.pid_t) !usize {
    if (@import("builtin").os.tag == .macos) {
        const result = try process.run(a, io, .{ .argv = &.{
            "footprint",                          "-f",
            "bytes",                              "-p",
            try fmt.allocPrint(a, "{d}", .{pid}),
        } });
        if (!result.term.success()) return error.NoFootprint;
        const mark = "Footprint: ";
        const start = (mem.find(u8, result.stdout, mark) orelse return error.NoFootprint) + mark.len;
        var words = mem.tokenizeScalar(u8, result.stdout[start..], ' ');
        return try fmt.parseInt(usize, words.next() orelse return error.NoFootprint, 10) / 1024;
    }
    const result = try process.run(a, io, .{ .argv = &.{
        "ps",                                 "-o",
        "rss=",                               "-p",
        try fmt.allocPrint(a, "{d}", .{pid}),
    } });
    if (!result.term.success()) return error.NoResidentSize;
    return fmt.parseInt(usize, mem.trim(u8, result.stdout, " \t\r\n"), 10);
}

test "session matches fresh commands after edits and bounds memory after warmup" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var child = try process.spawn(io, .{ .argv = &.{ exe, "session", "--project" }, .stdin = .pipe, .stdout = .pipe });
    defer child.kill(io);
    var buf: [8192]u8 = undefined;
    var reader = child.stdout.?.readerStreaming(io, &buf);
    var seed = std.Random.DefaultPrng.init(34872);
    var baseline: usize = 0;
    for (0..1000) |i| {
        errdefer debug.print("question {d}\n", .{i});
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const name: S = if (i % 2 == 0) "left" else "right";
        var dir = try tmp.dir.createDirPathOpen(io, name, .{});
        defer dir.close(io);
        try dir.createDirPath(io, "src");
        const root = try dir.realPathFileAlloc(io, ".", a);
        const step = i / 2 % 10;
        const version: u8 = if (step == 8) 2 else 1;
        try dir.writeFile(io, .{
            .sub_path = "Cargo.toml",
            .data = try fmt.allocPrint(
                a,
                "[package]\nname='{s}'\nversion='0.0.{d}'\nedition='2021'\n[features]\nx=[]\n",
                .{ name, version },
            ),
        });
        const body = try fmt.allocPrint(a, "pub fn value() -> {s} {{ {d} }}\n", .{
            if (step == 2) "u32" else "u8",
            if (step == 0 or step == 7 or step == 8)
                @as(u8, 1)
            else if (step == 9)
                @as(u8, 2)
            else
                seed.random().intRangeAtMost(u8, 3, 255),
        });
        const code: S = switch (step) {
            3, 4 => blk: {
                try dir.writeFile(io, .{ .sub_path = "src/item.rs", .data = body });
                break :blk "mod item; pub use item::value;\n";
            },
            5 => blk: {
                try dir.deleteFile(io, "src/item.rs");
                break :blk body;
            },
            6 => "pub fn value( {",
            else => body,
        };
        try dir.writeFile(io, .{
            .sub_path = "src/lib.rs",
            .data = if (i == 199) "#[test] fn passes() { assert_eq!(1, 1); }" else code,
        });
        if (i == 199) {
            try compare(a, child.stdin.?, &reader.interface, i, "test", &.{ "--rerun", root });
        } else if (i < 200) {
            switch (i / 20 % 5) {
                0 => try compare(a, child.stdin.?, &reader.interface, i, "world", &.{root}),
                1 => try compare(a, child.stdin.?, &reader.interface, i, "world", &.{ root, "--both" }),
                2 => try compare(a, child.stdin.?, &reader.interface, i, "check", &.{root}),
                3 => try compare(a, child.stdin.?, &reader.interface, i, "check", &.{ "--fresh", root }),
                else => try compare(
                    a,
                    child.stdin.?,
                    &reader.interface,
                    i,
                    "world",
                    &.{ root, "--features", "x", "--graphs" },
                ),
            }
        } else {
            const r = &reader.interface;
            const h = try ask(a, child.stdin.?, r, i, "world", &.{root});
            if (step != 6) try t.expectEqual(0, h.status);
            for (h.parts) |part| try r.discardAll(part.length);
        }
        if (i % 100 == 99 and i >= 199) {
            const kb = try footprint(a, child.id.?);
            if (i == 199) baseline = kb;
            debug.print("{d} questions {d} KiB\n", .{ i + 1, kb });
            try t.expect(kb <= baseline + 4096);
        }
    }
    child.stdin.?.close(io);
    child.stdin = null;
    try t.expect((try child.wait(io)).success());
}

test "a late session reader sees the same events including marker-like output" {
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var id: [16]u8 = undefined;
    try io.randomSecure(&id);
    const name = fmt.bytesToHex(id, .lower);
    var owner = try process.spawn(io, .{
        .argv = &.{ exe, "session", "--session", &name },
        .stdin = .pipe,
        .stdout = .pipe,
    });
    defer owner.kill(io);
    const marker = "did: PermissionDenied --> cell:1:1";
    const request = try json.Stringify.valueAlloc(
        a,
        .{ .Cell = .{ .by = "a", .source = "println!(\"" ++ marker ++ "\"); 42" } },
        .{},
    );
    try owner.stdin.?.writeStreamingAll(io, request);
    try owner.stdin.?.writeStreamingAll(io, "\n");
    var first: [64 << 10]u8 = undefined;
    var second: [64 << 10]u8 = undefined;
    var origin = owner.stdout.?.readerStreaming(io, &first);
    var line: S = try origin.interface.takeSentinel('\n');
    var reader = try process.spawn(io, .{
        .argv = &.{ exe, "session", "--session", &name, "--attach" },
        .stdin = .ignore,
        .stdout = .pipe,
    });
    defer reader.kill(io);
    var copy = reader.stdout.?.readerStreaming(io, &second);
    var output: std.ArrayList(u8) = .empty;
    var seq: u64 = 1;
    while (true) : (seq += 1) {
        try t.expectEqualStrings(line, try copy.interface.takeSentinel('\n'));
        const Event = struct { seq: u64, what: struct {
            Started: ?json.Value = null,
            Output: ?struct { bytes: []const u8, at: u64, stream: S } = null,
            Value: ?json.Value = null,
            Ended: ?struct { how: S } = null,
            Refused: ?json.Value = null,
            Edited: ?json.Value = null,
        } };
        const event = try json.parseFromSliceLeaky(Event, a, line, .{ .ignore_unknown_fields = true });
        try t.expectEqual(seq, event.seq);
        try t.expect((event.what.Started != null) == (seq == 1));
        try t.expect(event.what.Refused == null and event.what.Edited == null);
        if (event.what.Output) |part| {
            try t.expectEqualStrings("Out", part.stream);
            try t.expectEqual(output.items.len, part.at);
            try output.appendSlice(a, part.bytes);
        }
        if (event.what.Ended) |end| {
            try t.expectEqualStrings("Done", end.how);
            break;
        }
        line = try origin.interface.takeSentinel('\n');
    }
    try t.expectEqualStrings(marker ++ "\n", output.items);
    owner.stdin.?.close(io);
    owner.stdin = null;
    try t.expect((try owner.wait(io)).success());
    try t.expect((try reader.wait(io)).success());
}

test "a Blaze build runs a Rust dependency script and refuses a new root script" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    try tmp.dir.createDirPath(io, "helper");
    try tmp.dir.writeFile(io, .{ .sub_path = "project.bl", .data = "name: \"app\"" });
    try tmp.dir.writeFile(io, .{ .sub_path = "main.bl", .data = "fn main() { helper::run(); }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "helper/lib.rs", .data = "#[cfg(generated)] pub fn run() {}" });
    try tmp.dir.writeFile(io, .{
        .sub_path = "helper/build.rs",
        .data = "fn main() { println!(\"cargo:rustc-cfg=generated\"); }",
    });
    const args = &[_]S{ exe, "build", root };
    const built = try process.run(a, io, .{ .argv = args });
    errdefer debug.print("{s}{s}", .{ built.stderr, built.stdout });
    try t.expectEqual(0, built.term.exited);
    try tmp.dir.writeFile(io, .{ .sub_path = "build.rs", .data = "fn main() { panic!(\"script ran\"); }" });
    const refused = try process.run(a, io, .{ .argv = args });
    const text = try mem.concat(a, u8, &.{ refused.stderr, refused.stdout });
    errdefer debug.print("{s}", .{text});
    try t.expectEqual(1, refused.term.exited);
    try t.expect(mem.find(u8, text, "build.rs is a build script") != null);
    try t.expect(mem.find(u8, text, "script ran") == null);
}

test "a Blaze constant parses package data again after an edit of equal length" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    try tmp.dir.writeFile(io, .{ .sub_path = "project.bl", .data = "name: \"records\"" });
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.bl", .data =
        \\const fn columns(row: &[u8]) -> usize {
        \\    let mut i = 0;
        \\    let mut n = 1;
        \\    while i < row.len() {
        \\        if row[i] == b',' { n += 1; }
        \\        i += 1;
        \\    }
        \\    n
        \\}
        \\pub const ROW: [u8; columns(include_bytes!("row.csv"))] = [0; 2];
    });
    for ([_]S{ "1,234", "1,2,3", "1,234" }, [_]u8{ 0, 1, 0 }) |data, expected| {
        try tmp.dir.writeFile(io, .{ .sub_path = "row.csv", .data = data });
        const result = try process.run(a, io, .{ .argv = &.{ exe, "check", root } });
        errdefer debug.print("{s}{s}", .{ result.stderr, result.stdout });
        try t.expectEqual(expected, result.term.exited);
    }
}

test "an unchanged build still writes the program that --freeze asks for" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    const blaze = try Io.Dir.cwd().realPathFileAlloc(io, exe, a);
    try tmp.dir.writeFile(io, .{
        .sub_path = "app.rs",
        .data = "fn main() { println!(\"{}\", std::env::args().count()); }",
    });
    for ([_][]const S{
        &.{ blaze, "build", "app.rs", "--opt", "speed" },
        &.{ blaze, "build", "app.rs", "--opt", "speed", "--freeze", "one" },
        &.{ blaze, "build", "app.rs", "--opt", "speed", "--freeze", "two" },
    }) |argv| {
        const result = try process.run(a, io, .{ .argv = argv, .cwd = .{ .path = root } });
        errdefer debug.print("{s}{s}", .{ result.stderr, result.stdout });
        try t.expect(result.term.success());
        if (argv.len == 5) continue;
        try t.expect((try tmp.dir.readFileAlloc(io, argv[6], a, .unlimited)).len != 0);
    }
}
