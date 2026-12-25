//! One rustc invocation for a batch of portable checksum functions.
//! Keep the reference compiler and its executable in the ladder's sandboxes.
const std = @import("std");
const packages = @import("packages.zig");
const rustc = packages.rustc;
const A = std.mem.Allocator;
const S = []const u8;

pub const Case = struct {
    source: S,
    input: u32,
    expected: u32,
    seed: u64 = 0,
};

fn program(a: A, cases: []const Case) !S {
    var text: std.ArrayList(u8) = .empty;
    for (cases, 0..) |row, i| {
        try text.print(
            a,
            "mod sample{d} {{\n{s}\npub fn run() -> u32 {{ checksum(std::hint::black_box({d}u32)) }}\n}}\n",
            .{ i, row.source, row.input },
        );
    }
    try text.appendSlice(a, "fn main() {\n");
    for (0..cases.len) |i| try text.print(a, "println!(\"{{}}\", sample{d}::run());\n", .{i});
    try text.appendSlice(a, "}\n");
    return text.items;
}

/// The caller owns the arena. A missing toolchain or sandbox gives no verdict.
pub fn compare(a: A, io: std.Io, cases: []const Case) !void {
    std.debug.assert(cases.len > 0);
    if (cases.len > 256) return error.StreamTooLong;
    const cwd = std.Io.Dir.cwd();
    const dir = try rustc.scratchDir(a, io);
    defer cwd.deleteTree(io, dir) catch |err| std.log.err("remove {s}: {t}", .{ dir, err });
    const compiler = try rustc.Confined.init(a, io, dir, &.{});
    const src = try std.fs.path.join(a, &.{ dir, "entry.rs" });
    const exe = try std.fs.path.join(a, &.{ dir, "oracle" });
    try cwd.writeFile(io, .{ .sub_path = src, .data = try program(a, cases) });
    const argv = try rustc.command(a, .abort, &.{ "--edition=2024", "--cap-lints=allow", src, "-o", exe }, &.{});
    try compiler.build(a, io, argv);
    const env = std.process.Environ.Map.init(a);
    const said = try packages.confined.capture(a, io, dir, exe, &.{}, true, &env);
    switch (said.end) {
        .limit => |limit| return switch (limit) {
            .slow => error.Timeout,
            .loud => error.StreamTooLong,
        },
        .term => |term| if (!term.success()) {
            std.debug.print("rustc program {f}: {s}\n", .{ term, said.stderr });
            return error.StatusMismatch;
        },
    }
    var lines = std.mem.splitScalar(u8, said.stdout, '\n');
    for (cases) |row| {
        const line = lines.next() orelse return error.StdoutMismatch;
        if (try std.fmt.parseInt(u32, line, 10) != row.expected) {
            std.debug.print("seed {d} input {d} expected {d} rustc {s}\n{s}\n", .{
                row.seed,
                row.input,
                row.expected,
                line,
                row.source,
            });
            return error.StdoutMismatch;
        }
    }
    if ((lines.next() orelse return error.StdoutMismatch).len != 0 or lines.next() != null) return error.StdoutMismatch;
}
