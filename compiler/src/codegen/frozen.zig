//! A program as the front end hands it to the optimizer, in a file. `lab_main.zig` makes the executable from there, so
//! a change of the optimizer or of code generation is tried on whole programs without the rest of the compiler.
const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../ir/ssa/mod.zig");
const executable = @import("executable.zig");
const heap_image = @import("../store/heap_image.zig");
const Io = std.Io;
const S = []const u8;
const fs = std.fs;

pub const Program = struct {
    target: executable.Target,
    module: ssa.Module,
    entry: ssa.FnId,
    /// One for each function.
    symbols: []const S,
    libraries: []const S,
    name: S,
};

const Failure = error{None};
const File = heap_image.Image(Program, Failure, 0);
/// What the front end and the optimizer have to agree on: the instructions and all that a module consists of.
const shaped = @import("../fast/shape.zig").all(&.{Program});

fn key() heap_image.Key {
    var out: heap_image.Key = undefined;
    var h = std.crypto.hash.Blake3.init(.{});
    // Not the processor: a compiler for one saves what an optimizer for another reads. `shaped` has sizes and places.
    h.update(&.{ @backingInt(builtin.cpu.arch.endian()), @intFromBool(std.debug.runtime_safety) });
    h.update(std.mem.asBytes(&shaped));
    h.final(&out);
    return out;
}

pub fn write(io: Io, a: std.mem.Allocator, path: S, program: *const Program) !void {
    const dir = fs.path.dirname(path) orelse ".";
    try Io.Dir.cwd().createDirPath(io, dir);
    var open = try Io.Dir.cwd().openDir(io, dir, .{});
    defer open.close(io);
    var strange: ?anyerror = null;
    _ = try File.save({}, &strange, &.{}, a, io, open, fs.path.basename(path), key(), program, 0);
}

/// Nothing frees it: a program that reads one ends soon. `error.OtherImage` says that the instructions changed since.
pub fn read(io: Io, a: std.mem.Allocator, path: S) !*Program {
    return (try image(io, a, path)).root;
}

fn image(io: Io, a: std.mem.Allocator, path: S) !File {
    var open = try Io.Dir.cwd().openDir(io, fs.path.dirname(path) orelse ".", .{});
    defer open.close(io);
    return try File.open(io, open, fs.path.basename(path), key(), a) orelse error.FileNotFound;
}

test "a saved program comes back with its columns, and only under its own shape" {
    // No image is mapped there.
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var b = try ssa.SsaBuilder.init(a, "twice", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.add(try b.param(0), try b.param(0)));
    var m: ssa.Module = .{};
    _ = try m.addFunction(a, try b.finish());
    const path = try fs.path.join(a, &.{ home, "program" });
    try write(
        t.io,
        a,
        path,
        &.{ .target = .aarch64_macos, .module = m, .entry = 0, .symbols = &.{"twice"}, .libraries = &.{}, .name = "p" },
    );
    const file = try image(t.io, a, path);
    // Each image has a fixed address, which the next test needs.
    defer file.close();
    const back = file.root;
    try t.expectEqualStrings("twice", back.symbols[0]);
    try t.expectEqual(1, back.module.functions.items.len);
    try t.expectEqualSlices(
        ssa.Op,
        m.functions.items[0].insts.items(.op),
        back.module.functions.items[0].insts.items(.op),
    );
    try t.expectError(error.FileNotFound, read(t.io, a, try fs.path.join(a, &.{ home, "none" })));
}
