//! Compares a packaged program with rustc's, both confined.
const std = @import("std");
const host = @import("mod.zig");
const native = @import("../mono/native.zig");
const scratchDir = native.scratchDir;
const rustc = native.rustc;
const Image = @import("../../codegen/aarch64/types.zig").CompiledModule;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

/// `unit` is a published crate without a build script or dependencies, so
/// rustc runs none of its code. Both executables run in the host sandbox.
/// They are never loaded into this process, which rules out the JIT.
pub fn compareConfined(a: A, io: Io, worker: S, name: S, unit: @import("../package/mod.zig").Unit, source: S, image: *const Image, entry: u32, panic: @import("../package/cfg.zig").Panic) !void {
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const tmp = arena.allocator();
    const cwd = Io.Dir.cwd();
    const join = std.fs.path.join;
    const dir = try scratchDir(tmp, io);
    defer cwd.deleteTree(io, dir) catch |err| std.log.err("remove {s}: {t}", .{ dir, err });
    const src = try join(tmp, &.{ dir, "source" });
    try cwd.createDir(io, src, .fromMode(0o700));
    const main = try join(tmp, &.{ src, "main.rs" });
    try cwd.writeFile(io, .{ .sub_path = main, .data = source });
    const lib = try join(tmp, &.{ dir, try std.fmt.allocPrint(tmp, "lib{s}.rlib", .{name}) });
    var args: std.ArrayList(S) = .empty;
    try args.appendSlice(tmp, &.{ "--crate-type=rlib", "--cap-lints=allow", "--crate-name", name, unit.root, "-o", lib, "--edition", switch (unit.edition) {
        .rust2015 => "2015",
        .rust2018 => "2018",
        .rust2021 => "2021",
        .rust2024 => "2024",
        else => return error.GapPackagedEdition,
    } });
    for (unit.features) |feature| try args.appendSlice(tmp, &.{ "--cfg", try std.fmt.allocPrint(tmp, "feature=\"{s}\"", .{feature}) });
    try rustc(tmp, io, panic, args.items);
    const oracle = try join(tmp, &.{ dir, "oracle" });
    const linked = try join(tmp, &.{ dir, "linked" });
    try rustc(tmp, io, panic, &.{ "--edition=2024", "-lSystem", "--extern", try std.fmt.allocPrint(tmp, "{s}={s}", .{ name, lib }), main, "-o", oracle });
    try @import("../../codegen/macho.zig").writeExecutableFile(tmp, io, linked, image, entry, "program");
    var outputs: [2]S = undefined;
    for ([_]S{ oracle, linked }, [_]S{ "oracle-out", "linked-out" }, &outputs) |exe, leaf, *text| {
        const out = try join(tmp, &.{ dir, leaf });
        try cwd.createDir(io, out, .fromMode(0o700));
        var runner: host.Runner = .{ .io = io, .worker = worker, .program = .{} };
        const result = runner.run(tmp, exe, src, out, &.{}) catch |err| {
            std.log.err("{s}: {t}: {s}", .{ leaf, err, runner.diagnostic });
            return err;
        };
        if (result.stderr.len != 0) return error.StderrMismatch;
        text.* = result.stdout;
    }
    // Silence would match silence, so the program has to say something.
    if (outputs[0].len == 0) return error.SilentProgram;
    if (!std.mem.eql(u8, outputs[0], outputs[1])) return error.StdoutMismatch;
}
