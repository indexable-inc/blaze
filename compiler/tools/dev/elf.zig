//! The machine code between marks in an object file that an assembler made for ELF.
const std = @import("std");
const S = []const u8;
const mem = std.mem;

/// After each instruction: its end, whatever its length.
const mark = [_]u8{ 0x01, 0x02, 0xfe, 0xfd, 0xaa, 0xbb, 0xcc, 0xdd };
pub const mark_text = std.fmt.comptimePrint(".byte {d},{d},{d},{d},{d},{d},{d},{d}\n", .{
    mark[0],
    mark[1],
    mark[2],
    mark[3],
    mark[4],
    mark[5],
    mark[6],
    mark[7],
});

/// `count` pieces, each before a mark in the largest section with code. The first section is empty where the assembler
/// was given another.
pub fn marked(a: mem.Allocator, file: S, count: usize) ![]const S {
    if (file.len < 64 or !mem.eql(u8, file[0..6], "\x7fELF\x02\x01")) return error.NotElf64;
    const heads = mem.readInt(u64, file[0x28..0x30], .little);
    const size = mem.readInt(u16, file[0x3a..0x3c], .little);
    const n = mem.readInt(u16, file[0x3c..0x3e], .little);
    if (size != 64) return error.NotElf64;
    var code: S = "";
    for (0..n) |i| {
        const at = std.math.cast(usize, heads + i * size) orelse return error.BadSection;
        if (at > file.len or file.len - at < 64) return error.BadSection;
        const h = file[at..][0..64];
        const executable = 4;
        const progbits = 1;
        if (mem.readInt(u32, h[4..8], .little) != progbits or mem.readInt(u64, h[8..16], .little) & executable == 0) {
            continue;
        }
        const start = mem.readInt(u64, h[24..32], .little);
        const len = mem.readInt(u64, h[32..40], .little);
        if (start > file.len or len > file.len - start) return error.BadSection;
        if (len > code.len) code = file[@intCast(start)..][0..@intCast(len)];
    }
    const pieces = try a.alloc(S, count);
    var it = mem.splitSequence(u8, code, &mark);
    for (pieces) |*piece| piece.* = it.next() orelse return error.MissingMark;
    if ((it.next() orelse return error.MissingMark).len != 0 or it.next() != null) return error.MissingMark;
    return pieces;
}
