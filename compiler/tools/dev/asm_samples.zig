//! What the sampler inside a program writes and `dev asm-diff` reads: a file of 64-bit words that both map, so that
//! nothing has to run when the program ends, however it ends.
const std = @import("std");
const S = []const u8;
const Allocator = std.mem.Allocator;
const ArrayList = std.ArrayList;
const assert = std.debug.assert;
const mem = std.mem;
const testing = std.testing;

/// Tells the sampler where the file is.
pub const variable = "BLAZE_DEV_SAMPLES";
pub const magic: u64 = 0x31736d61735f7662;
pub const frames_max = 64;

/// The first words of the file.
pub const Head = extern struct {
    magic: u64,
    /// Of `samples` and `names`, how many are used. Each grows only after what it counts is there.
    words: u64,
    letters: u64,
    /// Samples that found no room.
    lost: u64,
};

pub const words_max = 8 << 20;
pub const letters_max = 1 << 20;
pub const file_size = @sizeOf(Head) + 8 * words_max + letters_max;

comptime {
    assert(@sizeOf(Head) % 8 == 0);
}

/// Set in an address outside the program, which is the start of the function there. Others are as the file has them,
/// wherever the program was loaded.
pub const outside: u64 = 1 << 63;

/// One thread at one moment: where it is, the return address in its link register, and the return addresses up its
/// stack.
pub const Sample = struct { pc: u64, link: u64, callers: []const u64 };

pub const Samples = struct {
    list: []const Sample,
    /// Names of the functions outside.
    names: std.AutoHashMapUnmanaged(u64, S),
    lost: u64,
};

pub fn read(a: Allocator, file: S) !Samples {
    if (file.len != file_size) return error.BadSamples;
    const head = mem.bytesToValue(Head, file[0..@sizeOf(Head)]);
    if (head.magic == 0) return error.SamplerDidNotStart;
    if (head.magic != magic or head.words > words_max or head.letters > letters_max) return error.BadSamples;
    const words = try a.alloc(u64, @intCast(head.words));
    @memcpy(mem.sliceAsBytes(words), file[@sizeOf(Head)..][0 .. 8 * words.len]);
    var list: ArrayList(Sample) = .empty;
    var at: usize = 0;
    // A sample is its length, two addresses and the callers.
    while (at < words.len) {
        const count: usize = @intCast(words[at]);
        if (count > frames_max or words.len - at < 3 + count) return error.BadSamples;
        try list.append(a, .{ .pc = words[at + 1], .link = words[at + 2], .callers = words[at + 3 ..][0..count] });
        at += 3 + count;
    }
    const letters = file[@sizeOf(Head) + 8 * words_max ..][0..@intCast(head.letters)];
    var names: std.AutoHashMapUnmanaged(u64, S) = .empty;
    at = 0;
    // A name is the address of its function, the letters and a zero.
    while (at < letters.len) {
        if (letters.len - at < 9) return error.BadSamples;
        const name = mem.sliceTo(letters[at + 8 ..], 0);
        try names.put(a, mem.readInt(u64, letters[at..][0..8], .little), try a.dupe(u8, name));
        at += 9 + name.len;
    }
    return .{ .list = list.items, .names = names, .lost = head.lost };
}

test "samples and names come back as they were written, and a cut file is refused" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const file = try a.alloc(u8, file_size);
    @memset(file, 0);
    try testing.expectError(error.SamplerDidNotStart, read(a, file));
    const words = [_]u64{ 1, 0x1000, 0x2000, 0x3000, 0, outside | 0x99, 7 };
    const letters = mem.asBytes(&@as(u64, outside | 0x99)) ++ "memmove\x00";
    const head: Head = .{ .magic = magic, .words = words.len, .letters = letters.len, .lost = 0 };
    @memcpy(file[0..@sizeOf(Head)], mem.asBytes(&head));
    @memcpy(file[@sizeOf(Head)..][0..@sizeOf(@TypeOf(words))], mem.asBytes(&words));
    @memcpy(file[@sizeOf(Head) + 8 * words_max ..][0..letters.len], letters);
    const got = try read(a, file);
    try testing.expectEqual(2, got.list.len);
    try testing.expectEqualSlices(u64, &.{0x3000}, got.list[0].callers);
    try testing.expectEqualStrings("memmove", got.names.get(got.list[1].pc).?);
    file[@sizeOf(Head)] = 60;
    try testing.expectError(error.BadSamples, read(a, file));
}
