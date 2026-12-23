//! Asks the Mac's own programs each case of recorded.zig again, and prints that file with their answers. After a new
//! case, with any output, from compiler/: zig run src/base/record.zig -- src/base/recorded.zig > new
const std = @import("std");
const recorded = @import("recorded.zig");
const Case = recorded.Case;
const S = []const u8;

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    if (args.len != 2) return error.NameTheFile;
    const old = try std.Io.Dir.cwd().readFileAlloc(init.io, args[1], a, .unlimited);
    const table = std.mem.find(u8, old, "\npub const sed = ") orelse return error.NoTable;
    const after = std.mem.find(u8, old, "\npub fn check(") orelse return error.NoCheck;
    var buffer: [4096]u8 = undefined;
    var out = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    const w = &out.interface;
    try w.writeAll(old[0..table]);
    inline for (.{ "sed", "awk", "grep" }) |name| {
        try w.print("\npub const {s} = [_]Case{{\n", .{name});
        try rows(a, init.io, w, name, &@field(recorded, name));
        try w.writeAll("};\n");
    }
    try w.writeAll("\npub const core = [_]struct { []const u8, []const Case }{\n");
    for (recorded.core) |entry| {
        try w.print("    .{{ \"{s}\", &.{{\n", .{entry[0]});
        try rows(a, init.io, w, entry[0], entry[1]);
        try w.writeAll("    } },\n");
    }
    try w.writeAll("};\n");
    try w.writeAll(old[after..]);
    try w.flush();
}

fn rows(a: std.mem.Allocator, io: std.Io, w: *std.Io.Writer, name: S, cases: []const Case) !void {
    const program = for ([_]S{ "/bin", "/usr/bin" }) |dir| {
        const full = try std.fs.path.join(a, &.{ dir, name });
        std.Io.Dir.cwd().access(io, full, .{}) catch |err| if (err == error.FileNotFound) continue else return err;
        break full;
    } else return error.NoSuchProgram;
    for (cases) |case| {
        const status, const output = try ask(a, io, program, case);
        try w.writeAll("    .{ .args = &.{");
        for (case.args, 0..) |arg, i| {
            try w.writeAll(if (i != 0) ", " else if (case.args.len > 1) " " else "");
            try string(w, arg);
        }
        try w.writeAll(if (case.args.len > 1) " }, .input = " else "}, .input = ");
        try string(w, case.input);
        try w.writeAll(", .output = ");
        try string(w, output);
        try w.print(", .status = {d} }},\n", .{status});
    }
}

fn ask(a: std.mem.Allocator, io: std.Io, program: S, case: Case) !struct { u8, S } {
    var env: std.process.Environ.Map = .init(a);
    try env.put("PATH", "/usr/bin:/bin");
    try env.put("LC_ALL", "C");
    var child = try std.process.spawn(io, .{
        .argv = try std.mem.concat(a, S, &.{ &.{program}, case.args }),
        .environ_map = &env,
        .cwd = .{ .path = "/var/empty" },
        .stdin = .pipe,
        .stdout = .pipe,
    });
    defer child.kill(io);
    // A case is smaller than a pipe holds, so the program need not read while this writes.
    if (case.input.len > 16 << 10) return error.CaseTooLarge;
    child.stdin.?.writeStreamingAll(io, case.input) catch |err| if (err != error.BrokenPipe) return err;
    child.stdin.?.close(io);
    child.stdin = null;
    var buffer: [4096]u8 = undefined;
    var reader = child.stdout.?.readerStreaming(io, &buffer);
    const output = try reader.interface.allocRemaining(a, .limited(1 << 20));
    return switch (try child.wait(io)) {
        .exited => |code| .{ code, output },
        else => error.ProgramWasStopped,
    };
}

fn string(w: *std.Io.Writer, text: S) !void {
    try w.writeByte('"');
    for (text) |c| switch (c) {
        '\n' => try w.writeAll("\\n"),
        '\t' => try w.writeAll("\\t"),
        '\r' => try w.writeAll("\\r"),
        '"', '\\' => try w.print("\\{c}", .{c}),
        0...8, 11...12, 14...31, 127...255 => try w.print("\\x{x:0>2}", .{c}),
        else => try w.writeByte(c),
    };
    try w.writeByte('"');
}
