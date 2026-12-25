const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../../ir/ssa/mod.zig");
const x86 = @import("../x86_64.zig");
const JitArena = @import("../jit.zig").JitArena;
const os_fast = @import("../../fast/os_fast.zig");
const testing = std.testing;

test "rust.code x86 JIT resolves external addresses and gives each image writable globals" {
    const windows = builtin.os.tag == .windows;
    if (builtin.cpu.arch != .x86_64 or !(windows or builtin.os.tag == .linux or builtin.os.tag.isDarwin())) {
        return error.SkipZigTest;
    }
    const a = testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const sym = try m.internExternSym(a, "strlen");
    const offset = 307;
    for ([_][]const u8{ "global", "external" }, 0..) |name, index| {
        var b = try ssa.SsaBuilder.init(a, name, &.{}, .ptr);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        try b.ret(if (index == 0) try b.globalAddr(offset) else try b.externAddr(sym));
        _ = try m.addFunction(a, try b.finish());
    }
    var image = try x86.compileModule(a, &m, if (windows) .native_windows else .native);
    defer image.deinit(a);
    var initial: [512]u8 = @splat(0);
    initial[offset] = 42;
    initial[initial.len - 1] = 91;
    image.globals = &initial;
    var first = try JitArena.load(a, &image);
    defer first.deinit();
    const Address = *const fn () callconv(.c) usize;
    const get_global = try first.getFn(Address, 0);
    const get_external = try first.getFn(Address, 1);
    const handle: ?*anyopaque = if (builtin.os.tag.isDarwin())
        @ptrFromInt(@as(usize, @bitCast(@as(isize, -2))))
    else
        null;
    const expected = (if (comptime windows)
        os_fast.moduleSymbol("ucrtbase.dll", "strlen")
    else
        os_fast.dlsym(handle, "strlen")) orelse return error.MissingTestSymbol;
    try testing.expectEqual(@intFromPtr(expected), get_external());
    try testing.expect(first.globals.len >= initial.len);
    try testing.expectEqual(@intFromPtr(&first.globals[offset]), get_global());
    try testing.expectEqualSlices(u8, &initial, first.globals[0..initial.len]);
    const slot: *u8 = @ptrFromInt(get_global());
    slot.* = 77;
    var second = try JitArena.load(a, &image);
    defer second.deinit();
    const other_global = try second.getFn(Address, 0);
    try testing.expectEqual(@intFromPtr(&second.globals[offset]), other_global());
    try testing.expectEqual(@as(u8, 42), second.globals[offset]);
    try testing.expectEqual(@as(u8, 77), first.globals[offset]);
}
