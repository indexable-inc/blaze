//! Which file the loader of Linux opens for a library that a script (`rustc-link-lib`) or `#[link]` names: `libNAME.so`
//! in a directory that a script names or in one of the loader's, by the name in its `DT_SONAME`, as `ld` records it.
//! Only for a program of this machine: another one's libraries are not here. A linker script such as `libncurses.so`
//! (`INPUT(...)`) is not read yet, so its library stays one that cannot be linked.
const std = @import("std");
const builtin = @import("builtin");
const elf = std.elf;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const convention = @import("../ir/ssa/mod.zig").convention;
const Target = convention.Target;
const Witness = @import("files.zig").Witness;
const mem = std.mem;

const triple = @tagName(builtin.cpu.arch) ++ "-linux-gnu";
/// Where ld.so looks without `DT_RUNPATH`, and what `project/confined.zig` lets a program read. `/usr/local/lib` is
/// neither, so a library there is not found.
const system = [_]S{ "/lib/" ++ triple, "/usr/lib/" ++ triple, "/lib64", "/usr/lib64", "/lib", "/usr/lib" };

/// Whether a program for `target` loads the libraries of this machine.
pub fn here(target: Target) bool {
    return builtin.os.tag == .linux and convention.host == target and (target == .sysv or target == .aapcs64);
}

/// The loader's name for `name`, or null where no directory has it as a shared object. `dirs` come first, as `-L` does.
/// `witness` hears of each file that the answer follows from, also of those that are not there.
pub fn find(a: A, io: Io, name: S, verbatim: bool, dirs: []const S, witness: ?*Witness) !?S {
    const file = if (verbatim) name else try std.fmt.allocPrint(a, "lib{s}.so", .{name});
    for ([_][]const S{ dirs, &system }) |list| {
        for (list) |dir| {
            const path = try std.fs.path.join(a, &.{ dir, file });
            if (witness) |w| try w.sought(path);
            var f = Io.Dir.cwd().openFile(io, path, .{}) catch |err| switch (err) {
                error.FileNotFound, error.NotDir, error.AccessDenied => continue,
                else => return err,
            };
            defer f.close(io);
            return try soname(a, io, f) orelse continue;
        }
    }
    return null;
}

/// The `DT_SONAME` of a 64-bit little-endian shared object. Null for another file.
fn soname(a: A, io: Io, f: Io.File) !?S {
    var head: [64]u8 = undefined;
    if (try f.readPositionalAll(io, &head, 0) != head.len) return null;
    // ELFCLASS64, ELFDATA2LSB, ET_DYN.
    if (!mem.eql(u8, head[0..4], "\x7fELF") or head[4] != 2 or head[5] != 1 or int(u16, &head, 16) != 3) return null;
    const phnum = int(u16, &head, 0x38);
    const phdrs = try a.alloc(u8, @as(usize, phnum) * 56);
    if (try f.readPositionalAll(io, phdrs, int(u64, &head, 0x20)) != phdrs.len) return null;
    var dynamic: ?[2]u64 = null;
    for (0..phnum) |i| {
        if (int(u32, phdrs, 56 * i) == @backingInt(elf.PT.DYNAMIC)) {
            dynamic = .{ int(u64, phdrs, 56 * i + 8), int(u64, phdrs, 56 * i + 32) };
        }
    }
    const at, const size = dynamic orelse return null;
    const entries = try a.alloc(u8, @intCast(@min(size, 1 << 20)));
    if (try f.readPositionalAll(io, entries, at) != entries.len) return null;
    var strtab: ?u64 = null;
    var name: ?u64 = null;
    var i: usize = 0;
    while (i + 16 <= entries.len) : (i += 16) switch (int(u64, entries, i)) {
        elf.DT_NULL => break,
        elf.DT_STRTAB => strtab = int(u64, entries, i + 8),
        elf.DT_SONAME => name = int(u64, entries, i + 8),
        else => {},
    };
    // DT_STRTAB is an address: the segment that loads it says where it lies in the file.
    const address = strtab orelse return null;
    const offset = for (0..phnum) |k| {
        const p = 56 * k;
        const vaddr = int(u64, phdrs, p + 16);
        if (int(u32, phdrs, p) == @backingInt(elf.PT.LOAD) and
            vaddr <= address and
            address - vaddr < int(u64, phdrs, p + 32))
            break address - vaddr +| int(u64, phdrs, p + 8);
    } else return null;
    var text: [256]u8 = undefined;
    const n = try f.readPositionalAll(io, &text, offset +| (name orelse return null));
    const got = mem.sliceTo(text[0..n], 0);
    if (got.len == 0 or got.len == n or mem.findScalar(u8, got, '/') != null) return null;
    return try a.dupe(u8, got);
}

fn int(comptime T: type, bytes: []const u8, at: usize) T {
    if (at + @sizeOf(T) > bytes.len) return 0;
    return mem.readInt(T, bytes[at..][0..@sizeOf(T)], .little);
}

test "project.sonames a library is linked by the name that its file gives itself" {
    if (!here(convention.host orelse return error.SkipZigTest)) return error.SkipZigTest;
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Every glibc system has these, and no development package.
    try t.expectEqualStrings("libc.so.6", (try find(a, t.io, "libc.so.6", true, &.{}, null)).?);
    try t.expectEqualStrings("libgcc_s.so.1", (try find(a, t.io, "libgcc_s.so.1", true, &.{}, null)).?);
    // `-lNAME` through a link named as a script's directory has it.
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.symLink(t.io, "/lib/" ++ triple ++ "/libgcc_s.so.1", "libanswer.so", .{});
    try t.expectEqualStrings("libgcc_s.so.1", (try find(a, t.io, "answer", false, &.{dir}, null)).?);
    try t.expectEqual(null, try find(a, t.io, "answer", false, &.{}, null));
    // Each file that it follows from.
    var witness: Witness = .{ .a = a, .io = t.io };
    const empty = try std.fs.path.join(a, &.{ dir, "none" });
    try t.expectEqualStrings("libgcc_s.so.1", (try find(a, t.io, "answer", false, &.{ empty, dir }, &witness)).?);
    try t.expect(!witness.unsure);
    try t.expectEqual(2, witness.files.count());
    try t.expectEqual(null, witness.files.values()[0]);
    try t.expect(witness.files.values()[1] != null);
    // Not a shared object.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "libtext.so", .data = "INPUT(libtext.so.1)\n" });
    try t.expectEqual(null, try find(a, t.io, "text", false, &.{dir}, null));
}
