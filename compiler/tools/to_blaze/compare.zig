//! The differential test: every case built by Zig and, converted, by a released Blaze.
const std = @import("std");
const program = @import("program.zig");
const main = @import("main.zig");
const names = @import("names.zig");
const fmt = std.fmt;
const mem = std.mem;

/// A case has `pub fn run() i64`, or `pub fn runIn(gpa: std.mem.Allocator) !i64`.
pub fn run(
    a: mem.Allocator,
    p: *program.Program,
    out: *std.Io.Writer,
    dir: []const u8,
    zig: []const u8,
    blaze: []const u8,
) !u8 {
    const io = p.io;
    var ours: std.ArrayList(u8) = .empty;
    var theirs: std.ArrayList(u8) = .empty;
    try ours.appendSlice(
        a,
        "const std = @import(\"std\");\npub fn main(init: std.process.Init) !void {\n    var buffer: [64]u8 = undefined;\n    var file = std.Io.File.stdout().writerStreaming(init.io, &buffer);\n    const out = &file.interface;\n",
    );
    try theirs.appendSlice(
        a,
        "\nuse std::mem::Heap;\n\nfn main(cx: &Cx, out: Out, heap: Heap) -> Result<(), Error> {\n",
    );
    for (p.files.items) |file| {
        const stem = file.path[0 .. file.path.len - 4];
        const allocates = mem.indexOf(u8, file.tree.source, "pub fn runIn(") != null;
        try ours.print(a, "    try out.print(\"{{d}}\\n\", .{{{s}@import(\"cases/{s}\").run{s}}});\n", .{
            if (allocates) "try " else "",
            file.path,
            if (allocates) "In(std.heap.page_allocator)" else "()",
        });
        const module = try names.snake(a, stem);
        if (allocates) {
            try theirs.print(a, "    with a = heap.alloc() {{ out.line(cx, {s}::run_in().unwrap())?; }}\n", .{module});
        } else {
            try theirs.print(a, "    out.line(cx, {s}::run())?;\n", .{module});
        }
        try main.write(io, try fmt.allocPrint(a, "{s}/zig/cases/{s}", .{ dir, file.path }), file.tree.source);
    }
    try ours.appendSlice(a, "    try out.flush();\n}\n");
    try theirs.appendSlice(a, "    Ok(())\n}\n");
    var hash: std.hash.Wyhash = .init(0);
    if (try main.convert(a, p, out, .{ .dir = dir, .released = true, .top = 20, .hash = &hash }) != 0) {
        try out.writeAll("a case has a gap, so nothing was compared\n");
        return 1;
    }
    const at = std.Io.Dir.cwd();
    const root = try fmt.allocPrint(a, "{s}/src/lib.rs", .{dir});
    const modules = try at.readFileAlloc(io, root, a, .unlimited);
    try at.deleteFile(io, root);
    hash.update(theirs.items);
    // The released compiler answers from its store when a package of the same name changed.
    try main.write(
        io,
        try fmt.allocPrint(a, "{s}/Cargo.toml", .{dir}),
        try fmt.allocPrint(
            a,
            "[package]\nname = \"to_blaze_{x}\"\nversion = \"0.1.0\"\nedition = \"blaze-2026.11\"\n\n[profile.dev]\npanic = \"abort\"\n",
            .{hash.final()},
        ),
    );
    try main.write(
        io,
        try fmt.allocPrint(a, "{s}/src/main.rs", .{dir}),
        try mem.concat(a, u8, &.{ modules, theirs.items }),
    );
    try main.write(io, try fmt.allocPrint(a, "{s}/zig/main.zig", .{dir}), ours.items);
    const want = try std.process.run(a, io, .{
        .argv = &.{ zig, "run", "main.zig" },
        .cwd = .{ .path = try fmt.allocPrint(a, "{s}/zig", .{dir}) },
    });
    const have = try std.process.run(a, io, .{ .argv = &.{ blaze, "run", "." }, .cwd = .{ .path = dir } });
    if (want.term != .exited or want.term.exited != 0) {
        try out.print("zig: {s}\n", .{want.stderr});
        return 1;
    }
    var bad: usize = 0;
    var w = mem.tokenizeScalar(u8, want.stdout, '\n');
    var h = mem.tokenizeScalar(u8, have.stdout, '\n');
    for (p.files.items) |file| {
        const x = w.next() orelse "nothing";
        const y = h.next() orelse "nothing";
        const same = mem.eql(u8, x, y);
        if (!same) bad += 1;
        try out.print("{s: <20} zig {s: <20} blaze {s: <20}{s}\n", .{
            file.path,                      x, y,
            if (same) "" else " DIFFERENT",
        });
    }
    if (bad != 0) try out.print("{s}\n", .{have.stderr});
    try out.print("{d} of {d} cases agree\n", .{ p.files.items.len - bad, p.files.items.len });
    return @intFromBool(bad != 0 or have.term != .exited or have.term.exited != 0);
}
