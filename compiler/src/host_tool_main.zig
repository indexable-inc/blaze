//! What a confined build script starts. As `sh`, `make`, `sed` and the other names of `base/names.zig` it is that
//! program (`base/`). As `rustc`, `cc`, `c++`, `ar` or `ranlib` it
//! compiles nothing: it hands its command line, and the sources that a `rustc`
//! command names (or standard input for a C/C++ compiler `-` operand), to the driver, waits for the
//! answer and repeats it. See src/rust/host/tool_broker.zig.
const std = @import("std");
const Io = std.Io;
const S = []const u8;
const native_tool = @import("rust/host/native_tool.zig");
const Request = native_tool.Request;
const File = @import("rust/host/probes.zig").File;
const programs = @import("base/programs.zig");
const shell = @import("base/sh.zig");
const tool = @import("base/tool.zig");
const fmt = std.fmt;
const process = std.process;

pub fn main(init: process.Init) !void {
    try base(init);
    ask(init) catch |err| {
        // Its own fault is no answer either.
        std.debug.print("tool request: {t}\n", .{err});
        while (true) try Io.sleep(init.io, .fromSeconds(60), .awake);
    };
}

/// Returns when the name is not one of the base set.
fn base(init: process.Init) !void {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    const kind = programs.find(std.fs.path.basename(args[0])) orelse return;
    const words = try a.alloc(S, args.len);
    for (words, args) |*to, word| to.* = word;
    words[0] = std.fs.path.basename(args[0]);
    var env: tool.Env = .empty;
    for (init.environ_map.keys(), init.environ_map.values()) |name, value| try env.put(a, name, value);
    // The shell runs every program of the set in itself. `"$0" "$@"` is the program with its own words.
    const line = if (kind == .shell)
        words
    else
        try std.mem.concat(a, S, &.{ &.{ "sh", "-c", "\"$0\" \"$@\"" }, words });
    process.exit(shell.run(a, line, &env, @import("base/refuse.zig").now));
}

fn ask(init: process.Init) !void {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);
    // Without the directory no refusal could reach the driver, and a failed
    // status would be a wrong answer. Wait for the supervisor's limit.
    const root = init.environ_map.get("BLAZE_TOOLS") orelse while (true) try Io.sleep(io, .fromSeconds(60), .awake);
    const cwd = Io.Dir.cwd();
    const program = std.fs.path.basename(args[0]);
    const raw_args: []const S = @ptrCast(args[1..]);
    var files: std.ArrayList(File) = .empty;
    var stdin_b64: ?S = null;
    var stdin_too_large = false;
    if (std.mem.eql(u8, program, "rustc")) {
        for (raw_args) |arg| {
            if (std.mem.eql(u8, arg, "-")) {
                try files.append(a, .{ .name = arg, .text = try readStdin(a, io) });
            } else if (arg.len != 0 and arg[0] != '-') {
                // A name that is no file is no source: the driver says so if it needed one.
                const info = cwd.statFile(io, arg, .{}) catch continue;
                if (info.kind == .file) {
                    try files.append(
                        a,
                        .{
                            .name = arg,
                            .text = try cwd.readFileAlloc(io, arg, a, .limited(native_tool.stdin_limit_bytes)),
                        },
                    );
                }
            }
        }
    } else if (native_tool.readsStdin(program, raw_args)) {
        if (readStdin(a, io)) |raw| {
            const encoded = try a.alloc(u8, std.base64.standard.Encoder.calcSize(raw.len));
            stdin_b64 = std.base64.standard.Encoder.encode(encoded, raw);
        } else |err| switch (err) {
            error.StreamTooLong => stdin_too_large = true,
            else => return err,
        }
    }
    const request: Request = .{
        .files = files.items,
        .stdin_b64 = stdin_b64,
        .stdin_too_large = stdin_too_large,
        .program = program,
        .cwd = try cwd.realPathFileAlloc(io, ".", a),
        .args = raw_args,
    };
    const name = try fmt.allocPrint(a, "{d}-{d}", .{ std.c.getpid(), Io.Clock.awake.now(io).nanoseconds });
    const part = try fmt.allocPrint(a, "{s}/ask/{s}.part", .{ root, name });
    try cwd.writeFile(io, .{
        .sub_path = part,
        .data = try fmt.allocPrint(a, "{f}", .{std.json.fmt(request, .{})}),
        .flags = .{ .exclusive = true },
    });
    try cwd.rename(part, cwd, try fmt.allocPrint(a, "{s}/ask/{s}.json", .{ root, name }), io);
    const status = while (true) {
        break cwd.readFileAlloc(
            io,
            try fmt.allocPrint(a, "{s}/answer/{s}.status", .{ root, name }),
            a,
            .limited(16),
        ) catch |err| switch (err) {
            error.FileNotFound => {
                try Io.sleep(io, .fromMilliseconds(1), .awake);
                continue;
            },
            else => return err,
        };
    };
    for ([_]S{ "out", "err" }, [_]Io.File{ .stdout(), .stderr() }) |kind, to| {
        const text = cwd.readFileAlloc(
            io,
            try fmt.allocPrint(a, "{s}/answer/{s}.{s}", .{ root, name, kind }),
            a,
            .limited(64 << 20),
        ) catch |err| switch (err) {
            // A refused command has only a status.
            error.FileNotFound => continue,
            else => return err,
        };
        try to.writeStreamingAll(io, text);
    }
    process.exit(try fmt.parseInt(u8, status, 10));
}

fn readStdin(a: std.mem.Allocator, io: Io) !S {
    var buffer: [4096]u8 = undefined;
    var in = Io.File.stdin().readerStreaming(io, &buffer);
    return in.interface.allocRemaining(a, .limited(native_tool.stdin_limit_bytes));
}
