//! Which library of the system a program for Linux needs and this machine lacks, before it starts. The loader would
//! stop at the first in its own words, and does not say what to do about it.
const std = @import("std");
const elf = std.elf;
const system = @import("../fast/system_libraries.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const mem = std.mem;

/// Folders in which every loader looks, and which a confined program can read (`confined.zig`).
fn folders(machine: elf.EM) []const S {
    return switch (machine) {
        .X86_64 => &.{
            "/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu", "/lib64",
            "/usr/lib64",            "/lib",                      "/usr/lib",
        },
        else => &.{
            "/lib/aarch64-linux-gnu", "/usr/lib/aarch64-linux-gnu", "/lib64",
            "/usr/lib64",             "/lib",                       "/usr/lib",
        },
    };
}

/// The rows of `system_libraries` that the image names, in its order. Null: this is no image of ours.
fn needs(a: A, bytes: S) !?struct { machine: elf.EM, libraries: []const *const system.Library } {
    var r = Io.Reader.fixed(bytes);
    const header = elf.Header.read(&r) catch return null;
    if (!header.is_64) return null;
    var out: std.ArrayList(*const system.Library) = .empty;
    var it = header.iterateProgramHeadersBuffer(bytes);
    const dynamic = while (it.next() catch return null) |p| {
        if (p.type == .DYNAMIC) break slice(bytes, p.offset, p.filesz) orelse return null;
    } else return .{ .machine = header.machine, .libraries = &.{} };
    const strings = for (0..dynamic.len / 16) |i| {
        if (word(dynamic, 2 * i) == elf.DT_STRTAB) break word(dynamic, 2 * i + 1);
    } else return null;
    // The table is told by its address.
    it = header.iterateProgramHeadersBuffer(bytes);
    const at = while (it.next() catch return null) |p| {
        if (p.type == .LOAD and strings >= p.vaddr and strings - p.vaddr < p.filesz) break strings - p.vaddr + p.offset;
    } else return null;
    for (0..dynamic.len / 16) |i| {
        if (word(dynamic, 2 * i) != elf.DT_NEEDED) continue;
        const from = std.math.cast(usize, at +| word(dynamic, 2 * i + 1)) orelse return null;
        if (from >= bytes.len) return null;
        const file = bytes[from .. mem.findScalarPos(u8, bytes, from, 0) orelse return null];
        if (system.ofFile(file)) |l| try out.append(a, l);
    }
    return .{ .machine = header.machine, .libraries = out.items };
}

fn word(bytes: S, index: usize) u64 {
    return mem.readInt(u64, bytes[8 * index ..][0..8], .little);
}

fn slice(bytes: S, at: u64, len: u64) ?S {
    if (at > bytes.len or len > bytes.len - at) return null;
    return bytes[@intCast(at)..][0..@intCast(len)];
}

/// Under `root`, "" for the machine itself. Null: nothing is missing, as far as this can tell.
fn absent(a: A, io: Io, root: S, bytes: S, more: ?S) !?*const system.Library {
    const need = try needs(a, bytes) orelse return null;
    if (need.libraries.len == 0) return null;
    // The loader's own list has folders that only one system knows. It names files by their path and ends each with a
    // zero.
    const list = Io.Dir.cwd().readFileAlloc(
        io,
        try mem.concat(a, u8, &.{ root, "/etc/ld.so.cache" }),
        a,
        .limited(64 << 20),
    ) catch |err| switch (err) {
        error.OutOfMemory => return err,
        else => "",
    };
    next: for (need.libraries) |l| {
        if (mem.find(u8, list, try std.fmt.allocPrint(a, "/{s}\x00", .{l.file})) != null) continue;
        for (folders(need.machine)) |dir| if (try there(a, io, &.{ root, dir, "/", l.file })) continue :next;
        var each = mem.tokenizeAny(u8, more orelse "", ":;");
        while (each.next()) |dir| if (try there(a, io, &.{ dir, "/", l.file })) continue :next;
        return l;
    }
    return null;
}

fn there(a: A, io: Io, parts: []const S) !bool {
    // One that cannot be looked at is the loader's to judge.
    Io.Dir.cwd().access(io, try mem.concat(a, u8, parts), .{}) catch |err|
        return err != error.FileNotFound and err != error.NotDir;
    return true;
}

/// Says why the program cannot start, or returns false.
pub fn refused(a: A, io: Io, file: S, w: *Io.Writer) !bool {
    if (@import("builtin").os.tag != .linux) return false;
    const bytes = try Io.Dir.cwd().readFileAlloc(io, file, a, .limited(1 << 31));
    const env = try @import("confined.zig").environment(a);
    const l = try absent(a, io, "", bytes, env.get("LD_LIBRARY_PATH")) orelse return false;
    try say(w, std.fs.path.basename(file), l);
    try w.flush();
    return true;
}

fn say(w: *Io.Writer, program: S, l: *const system.Library) !void {
    try w.print(
        "not run: `{s}` needs {s} of the library {s}, which this system does not have. Install the package of your system that has this file\n",
        .{ program, l.file, l.name },
    );
}

test "project.loaded a program that needs a missing library is refused by its name" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const elf64 = @import("../codegen/elf64.zig");
    const code: [16]u8 = @splat(0);
    for (std.enums.values(elf64.Machine), [_]S{ "usr/lib/x86_64-linux-gnu", "usr/lib64" }) |machine, dir| {
        const bytes = try elf64.emitLinkedElf(a, machine, .{
            .code = &code,
            .extern_syms = &.{ "exit", "snd_pcm_open", "libudev.so.1!udev_new" },
            .libraries = &.{ "libasound.so.2", "libGL.so.1" },
        });
        const need = (try needs(a, bytes)).?;
        try t.expectEqual(2, need.libraries.len);
        try t.expectEqualStrings("alsa", (try absent(a, t.io, root, bytes, null)).?.name);
        try tmp.dir.createDirPath(t.io, dir);
        try tmp.dir.writeFile(t.io, .{ .sub_path = try std.fs.path.join(a, &.{ dir, "libasound.so.2" }), .data = "" });
        try t.expectEqualStrings("libudev", (try absent(a, t.io, root, bytes, null)).?.name);
        // A folder of the caller, or the loader's list.
        const own = try std.fs.path.join(a, &.{ root, "own" });
        try tmp.dir.createDirPath(t.io, "own");
        try tmp.dir.writeFile(t.io, .{ .sub_path = "own/libudev.so.1", .data = "" });
        try t.expectEqual(null, try absent(a, t.io, root, bytes, own));
        try tmp.dir.createDirPath(t.io, "etc");
        try tmp.dir.writeFile(t.io, .{
            .sub_path = "etc/ld.so.cache",
            .data = "libudev.so.1\x00/opt/x/libudev.so.1\x00",
        });
        try t.expectEqual(null, try absent(a, t.io, root, bytes, null));
        try tmp.dir.deleteTree(t.io, "etc");
        // Every program without such a library starts, and so does what is no image of ours.
        try t.expectEqual(
            null,
            try absent(
                a,
                t.io,
                root,
                try elf64.emitLinkedElf(a, machine, .{ .code = &code, .extern_syms = &.{"exit"} }),
                null,
            ),
        );
        for ([_]usize{ 0, 63, 200, bytes.len / 2 }) |len| _ = try absent(a, t.io, root, bytes[0..len], null);
        try t.expectEqual(null, try absent(a, t.io, root, "#!/bin/sh\n", null));
    }
    var said: Io.Writer.Allocating = .init(a);
    try say(&said.writer, "player", system.linked("asound").?);
    try t.expectEqualStrings(
        "not run: `player` needs libasound.so.2 of the library alsa, which this system does not have. Install the package of your system that has this file\n",
        said.written(),
    );
}
