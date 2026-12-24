//! A program as the front end hands it to the optimizer, in a file. `lab_main.zig` makes the executable from there, so a
//! change of the optimizer or of code generation is tried on whole programs without the rest of the compiler.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const executable = @import("executable.zig");
const heap_image = @import("../store/heap_image.zig");
const Io = std.Io;
const S = []const u8;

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
    h.update(heap_image.layout_rules);
    h.update(std.mem.asBytes(&shaped));
    h.final(&out);
    return out;
}

pub fn write(io: Io, a: std.mem.Allocator, path: S, program: *const Program) !void {
    const dir = std.fs.path.dirname(path) orelse ".";
    try Io.Dir.cwd().createDirPath(io, dir);
    var open = try Io.Dir.cwd().openDir(io, dir, .{});
    defer open.close(io);
    var strange: ?anyerror = null;
    _ = try File.save({}, &strange, &.{}, a, io, open, std.fs.path.basename(path), key(), program, 0);
}

/// Nothing frees it: a program that reads one ends soon. `error.OtherImage` says that the instructions changed since.
pub fn read(io: Io, a: std.mem.Allocator, path: S) !*Program {
    var open = try Io.Dir.cwd().openDir(io, std.fs.path.dirname(path) orelse ".", .{});
    defer open.close(io);
    const file = try File.open(io, open, std.fs.path.basename(path), key(), a) orelse return error.FileNotFound;
    return file.root;
}
