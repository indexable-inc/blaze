//! The instruction behind an intrinsic that LLVM has for WebAssembly.
const std = @import("std");
const code = @import("wasm_op.zig");
const Slot = @import("inline_asm.zig").Slot;
const A = std.mem.Allocator;
const testing = std.testing;

pub const Row = enum(u8) {
    size = 0x3f,
    grow = 0x40,

    /// The first argument is the number of the memory, which the instruction holds.
    pub fn immediate(_: Row, index: usize, count: usize) bool {
        std.debug.assert(index < count);
        return index == 0;
    }
};

const rows = std.StaticStringMap(Row).initComptime(.{
    .{ "llvm.wasm.memory.size.i32", .size },
    .{ "llvm.wasm.memory.grow.i32", .grow },
});

pub fn find(link: []const u8) ?Row {
    return rows.get(link);
}

/// The body of a function without locals that takes the address of the operands, where there are any, and that of the
/// result. Each operand is a word of 32 bits, and so is the result.
pub fn body(a: A, row: Row, in: []const Slot, out: ?Slot) error{ OutOfMemory, InvalidVendorIntrinsic }![]const u8 {
    var text: std.ArrayList(u8) = .empty;
    const result = out orelse return error.InvalidVendorIntrinsic;
    if (result.size != 4 or in.len != @intFromBool(row == .grow)) return error.InvalidVendorIntrinsic;
    try text.appendSlice(a, &.{ code.get, @intFromBool(in.len != 0), code.wrap });
    for (in) |slot| {
        if (slot.size != 4) return error.InvalidVendorIntrinsic;
        try text.appendSlice(a, &.{ code.get, 0, code.wrap, 0x28, 0 });
        try offset(a, &text, slot.offset);
    }
    try text.appendSlice(a, &.{ @backingInt(row), 0 });
    try text.appendSlice(a, &.{ 0x36, 0 });
    try offset(a, &text, result.offset);
    try text.append(a, code.end);
    return text.items;
}

fn offset(a: A, text: *std.ArrayList(u8), n: u32) !void {
    var rest = n;
    while (rest >= 0x80) : (rest >>= 7) try text.append(a, @as(u8, @truncate(rest)) | 0x80);
    try text.append(a, @intCast(rest));
}

test "codegen.wasm_vendor growing memory reads its operand and writes the result in memory" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const row = find("llvm.wasm.memory.grow.i32").?;
    try testing.expect(row.immediate(0, 2) and !row.immediate(1, 2));
    const made = try body(arena.allocator(), row, &.{.{ .offset = 200, .size = 4 }}, .{ .offset = 0, .size = 4 });
    try testing.expectEqualStrings("\x20\x01\xa7\x20\x00\xa7\x28\x00\xc8\x01\x40\x00\x36\x00\x00\x0b", made);
    try testing.expectEqual(null, find("llvm.wasm.absent"));
    try testing.expectError(error.InvalidVendorIntrinsic, body(arena.allocator(), row, &.{}, null));
    try testing.expectError(
        error.InvalidVendorIntrinsic,
        body(arena.allocator(), row, &.{}, .{ .offset = 0, .size = 4 }),
    );
}
