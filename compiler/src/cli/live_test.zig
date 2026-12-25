//! Child commands for test-live-host. Every cell runs under the real sandbox.
const std = @import("std");
const builtin = @import("builtin");
const Io = std.Io;
const S = []const u8;
const expect = std.testing.expect;
const equal = std.testing.expectEqualStrings;
const debug = std.debug;
const mem = std.mem;
const process = std.process;

pub fn exercise(init: process.Init, blaze: S) !void {
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return;
    const a = init.arena.allocator();
    const io = init.io;
    var env = try init.environ_map.clone(a);
    const home = try @import("../project/confined.zig").scratch(a, io, &env);
    defer Io.Dir.cwd().deleteTree(io, home) catch |err| debug.print("could not remove {s} ({t})\n", .{ home, err });
    const dir = try Io.Dir.openDirAbsolute(io, home, .{});
    defer dir.close(io);
    try dir.createDirPath(io, ".blaze");
    try dir.symLink(
        io,
        try std.fs.path.join(a, &.{ env.get("HOME") orelse return error.MissingHome, ".blaze/library" }),
        ".blaze/library",
        .{ .is_directory = true },
    );
    try env.put("HOME", home);
    try dir.createDirPath(io, "work");
    const data: [2000]u8 = @splat('x');
    try dir.writeFile(io, .{ .sub_path = "work/small", .data = data[0..1000] });
    try dir.writeFile(io, .{ .sub_path = "work/medium", .data = data[0..1001] });
    try dir.writeFile(io, .{ .sub_path = "work/large", .data = &data });
    const work = try dir.realPathFileAlloc(io, "work", a);
    const test_case: Case = .{ .a = a, .io = io, .env = &env, .blaze = blaze, .work = work };
    try test_case.events();
    try dir.createDirPath(io, "work/packages/rowfixture/src");
    try dir.writeFile(io, .{ .sub_path = "work/project.bl", .data = "name: \"demo\"\n" });
    try dir.writeFile(io, .{
        .sub_path = "work/packages/rowfixture/src/lib.bl",
        .data = "pub fn value() -> i32 { 1 }\n",
    });
    try test_case.repl();
    try test_case.named(dir);
}

const Case = struct {
    a: mem.Allocator,
    io: Io,
    env: *const process.Environ.Map,
    blaze: S,
    work: S,

    fn events(c: Case) !void {
        const wire = @import("../project/events.zig");
        var child = try process.spawn(c.io, .{
            .argv = &.{ c.blaze, "session", "--behavior", "wrap=ask" },
            .environ_map = c.env,
            .cwd = .{ .path = c.work },
            .stdin = .pipe,
            .stdout = .pipe,
        });
        defer child.kill(c.io);
        var buf: [64 << 10]u8 = undefined;
        var reader = child.stdout.?.readerStreaming(c.io, &buf);
        const Kind = std.meta.Tag(wire.What);
        const Step = struct { request: S, cell: u32, kinds: []const Kind };
        const steps = [_]Step{
            .{ .cell = 1, .request =
            \\{"Cell":{"by":"a","source":"println!(\"did: fake PermissionDenied\"); vec![12i32,34]"}}
            , .kinds = &.{ .Started, .Output, .Value, .Ended } },
            .{ .cell = 1, .request =
            \\{"Sample":{"cell":1,"ask":{"path":[{"Item":1}],"skip":0,"items":1,"text":8,"depth":1}}}
            , .kinds = &.{ .Value, .Ended } },
            .{ .cell = 1, .request =
            \\{"Sample":{"cell":1,"ask":{"path":[{"Field":"bad"}],"skip":0,"items":1,"text":8,"depth":1}}}
            , .kinds = &.{ .Value, .Ended } },
            .{ .cell = 2, .request =
            \\{"Cell":{"by":"b","source":"fn result() -> Option<i32> { 42 }"}}
            , .kinds = &.{ .Started, .Problem, .Choice, .Ended } },
            .{ .cell = 3, .request =
            \\{"Cell":{"by":"b","source":"yes"}}
            , .kinds = &.{ .Started, .Edited, .Ended } },
            .{ .cell = 4, .request =
            \\{"Cell":{"by":"a","source":"let _ = std::fs::metadata(\".\"); std::env::var(format!(\"MISSING_{}\", 42)).is_ok()"}}
            , .kinds = &.{ .Started, .Touched, .Refused, .Value, .Ended } },
            .{ .cell = 5, .request =
            \\{"Cell":{"by":"a","source":"ls(\".\")"}}
            , .kinds = &.{ .Started, .Touched, .Value, .Ended } },
            .{ .cell = 6, .request =
            \\{"Cell":{"by":"a","source":"ls(\".\").where(.size > 1000).sort(-.size)"}}
            , .kinds = &.{ .Started, .Touched, .Value, .Ended } },
        };
        var seq: u64 = 0;
        for (steps, 0..) |step, i| {
            try child.stdin.?.writeStreamingAll(c.io, step.request);
            try child.stdin.?.writeStreamingAll(c.io, "\n");
            var seen: usize = 0;
            while (true) {
                const line = try reader.interface.takeSentinel('\n');
                errdefer debug.print("{s}\n{s}\n", .{ step.request, line });
                const event = try wire.event(c.a, line);
                seq += 1;
                try expect(event.seq == seq and event.cell == step.cell);
                if (std.meta.activeTag(event.what) == step.kinds[seen]) seen += 1;
                if (event.what == .Output) try expect(i == 0);
                if (event.what == .Refused) try equal("env=MISSING_42", event.what.Refused.grant);
                if (event.what == .Value) {
                    if (i == 1) try equal("34", event.what.Value.sample.Number);
                    if (i == 2) try expect(event.what.Value.sample == .InvalidStep);
                    if (i == 5) try equal("r4", event.what.Value.name);
                    if (step.cell == 5 or step.cell == 6) {
                        try expect(mem.find(u8, line, "blaze_rows::") == null);
                        const sample = event.what.Value.sample;
                        try expect(sample == .List);
                        const rows = sample.List.items;
                        try expect(rows.len == if (step.cell == 5) @as(usize, 3) else 2);
                        for (rows, 0..) |row, index| {
                            try expect(row == .Record);
                            const name = for (row.Record.fields) |field| {
                                if (mem.eql(u8, field.name, "name")) break field.value;
                            } else return error.MissingNameColumn;
                            try expect(name == .Text);
                            if (step.cell == 6) try equal(if (index == 0) "large" else "medium", name.Text.start);
                        }
                    }
                }
                if (event.what == .Ended) {
                    try expect(seen == step.kinds.len);
                    try expect(if (i == 3) event.what.Ended.how == .Refused else event.what.Ended.how == .Done);
                    break;
                }
            }
        }
        child.stdin.?.close(c.io);
        child.stdin = null;
        try expect((try child.wait(c.io)).success());
    }

    fn repl(c: Case) !void {
        var child = try process.spawn(c.io, .{
            .argv = &.{ c.blaze, "repl", "--json", "--limit", "1" },
            .environ_map = c.env,
            .cwd = .{ .path = c.work },
            .stdin = .pipe,
            .stdout = .pipe,
        });
        defer child.kill(c.io);
        var buffer: [64 << 10]u8 = undefined;
        var reader = child.stdout.?.readerStreaming(c.io, &buffer);
        const Step = struct { text: S, output: ?S = null, failure: ?S = null, contains: ?S = null };
        const steps = [_]Step{
            .{ .text = "let mut v = vec![10]" },
            .{ .text = "v.push(20); v.len()", .output = "2\n" },
            .{ .text = "v[0] = 99; panic!(\"abort\");", .failure = "panic" },
            .{ .text = "v[0] + r2 as i32", .output = "12\n" },
            .{ .text = "v[0] = 50; v[0]", .output = "50\n" },
            .{ .text = "undo()" },
            .{ .text = "v[0]", .output = "10\n" },
            .{ .text = "v[0] = 30; while std::hint::black_box(true) {}", .failure = "limit" },
            .{ .text = "v[0]", .output = "10\n" },
            .{ .text = "fn f() -> i32 { 1 }" },
            .{ .text = "f()", .output = "1\n" },
            .{ .text = "fn f() -> i32 { 2 }" },
            .{ .text = "f()", .output = "2\n" },
            .{ .text = "1 + 1", .output = "2\n" },
            .{ .text = "type Point(pub x: i32)" },
            .{ .text = "Point { x: 17 }", .contains = "x: 17" },
            .{ .text = "vec![Point { x: 18 }, Point { x: 19 }]", .contains = "x: 19" },
            .{ .text = "Err::<(), _>(std::io::Error::other(\"cell failure\"))?", .failure = "cell failure" },
            .{ .text = "project.packages()", .contains = "rowfixture" },
            .{ .text = "project.packages().count()", .output = "1\n" },
            .{ .text = "ls(\".\").where(.name == \"small\").lines()", .contains = "number: 1" },
            .{ .text = "edit(\"medium\").replace_all(\"m\", \"x\")", .contains = "1001" },
            .{ .text = "read(\"medium\")?.starts_with(\"m\")", .output = "true\n" },
            .{ .text = "ls(\".\").where(|row| { let _ = write(\"small\", &row.name); true })", .contains = ".run()" },
            .{ .text = "page(&vec![1, 2, 3], 2)", .output = "[3]\n" },
        };
        for (steps) |step| {
            try child.stdin.?.writeStreamingAll(c.io, try mem.concat(c.a, u8, &.{ step.text, "\n" }));
            const line = try reader.interface.takeDelimiter('\n') orelse return error.MissingCellReply;
            errdefer debug.print("{s}\n{s}\n", .{ step.text, line });
            const answer = try std.json.parseFromSliceLeaky(
                struct { status: u8, output: S, diagnostics: S },
                c.a,
                line,
                .{ .ignore_unknown_fields = true },
            );
            if (step.failure) |why| {
                try expect(answer.status != 0);
                try expect(mem.find(u8, answer.diagnostics, why) != null);
            } else {
                try expect(answer.status == 0);
                if (step.output) |output| try equal(output, answer.output);
                if (step.contains) |part| try expect(mem.find(u8, answer.output, part) != null);
                try expect(mem.find(u8, answer.output, "blaze_rows::") == null);
            }
        }
        child.stdin.?.close(c.io);
        child.stdin = null;
        try expect((try child.wait(c.io)).success());
    }

    fn eval(c: Case, name: S, text: S, expected: S) !void {
        const result = try process.run(c.a, c.io, .{
            .argv = &.{ c.blaze, "eval", "--session", name, "--grant", "fs=ro:input", text },
            .environ_map = c.env,
            .cwd = .{ .path = c.work },
            .stdout_limit = .limited(64 << 10),
            .stderr_limit = .limited(64 << 10),
        });
        errdefer debug.print("{s}: {s}\n{s}{s}\n", .{ name, text, result.stdout, result.stderr });
        try expect(result.term.success());
        try equal(expected, result.stdout);
    }

    fn stop(c: Case, home: Io.Dir, name: S) !void {
        const dir = try home.openDir(c.io, try std.fmt.allocPrint(c.a, ".blaze/repl/{x}", .{name}), .{});
        defer dir.close(c.io);
        try @import("live_server.zig").stop(c.a, c.io, dir);
    }

    fn named(c: Case, home: Io.Dir) !void {
        // Replaying the first binding would read the second file contents.
        const bind = "let saved = std::fs::read_to_string(\"input\").unwrap()";
        try home.writeFile(c.io, .{ .sub_path = "work/input", .data = "abc" });
        errdefer c.stop(home, "one") catch |err| debug.print("stop one ({t})\n", .{err});
        try c.eval("one", bind, "");
        try home.writeFile(c.io, .{ .sub_path = "work/input", .data = "abcde" });
        {
            errdefer c.stop(home, "two") catch |err| debug.print("stop two ({t})\n", .{err});
            try c.eval("two", bind, "");
            try c.eval("one", "saved.len()", "3\n");
            try c.eval("two", "saved.len()", "5\n");
        }
        try c.stop(home, "two");
        try c.stop(home, "one");
    }
};
