//! Compiled Rust in ELF files.
const std = @import("std");
const elf64 = @import("../../codegen/elf64.zig");
const x86_64 = @import("../../codegen/x86_64.zig");

test "rust.code ELF allocated sections cover executable and dynamic loader payloads" {
    const mono = @import("../mono/mod.zig");
    const prefix = mono.fixture[0..comptime std.mem.indexOf(u8, mono.fixture, "fn leaf").?];
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{};
    try @import("../compile.zig").single(a, prefix ++ "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { 37 }", null, &product);
    var compiled = try x86_64.compileModule(a, &product.module, .native);
    const plain = try elf64.emitExecutable(a, &compiled, 0);
    const info = try elf64.validateElf64(plain);
    const code = plain[info.text_offset..][0..info.text_size];
    const rows = [_]struct { bytes: []const u8, allocated: []const u8 }{
        .{ .bytes = plain, .allocated = ".text" },
        .{ .bytes = try elf64.emitWriteAndExitExecutable(a, "hello", 0), .allocated = ".text .rodata" },
        .{ .bytes = try elf64.emitLinkedExecutable(a, .{ .code = code, .rodata = "msg", .globals = "data" }), .allocated = ".text .rodata .data" },
        .{ .bytes = try elf64.emitLinkedExecutable(a, .{ .code = code, .rodata = "msg", .globals = "data", .extern_syms = &.{"exit"} }), .allocated = ".text .rodata .data .interp .dynstr .dynsym .hash .rela.dyn .got .dynamic" },
    };
    for (rows) |row| try elf64.expectAllocated(row.bytes, row.allocated);
    try compiled.global_patches.append(a, .{ .word_idx = 0, .target = .{ .global = 0 }, .rd = 0 });
    try std.testing.expectError(error.UnresolvedGlobal, elf64.emitExecutable(a, &compiled, 0));
    compiled.global_patches.clearRetainingCapacity();
    try compiled.extern_patches.append(a, .{ .word_idx = 0, .sym_id = 0, .rd = 0 });
    try std.testing.expectError(error.UnresolvedImport, elf64.emitExecutable(a, &compiled, 0));
}

test "rust.code Linux x86 entry passes the compiled return value to exit_group" {
    const mono = @import("../mono/mod.zig");
    const prefix = mono.fixture[0..comptime std.mem.indexOf(u8, mono.fixture, "fn leaf").?];
    const entry = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { status() }";
    const rows = [_]struct { []const u8, i32 }{
        .{ "fn status()->i32 { 0 }", 0 },
        .{ "fn status()->i32 { 7 }", 7 },
        .{ "fn status()->i32 { let mut i=0; let mut n=0; while i<10 {i=i+1; n=n+i;} n }", 55 },
    };
    for (rows) |row| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{};
        try @import("../compile.zig").single(a, try std.mem.concat(a, u8, &.{ prefix, row[0], entry }), null, &product);
        const compiled = try x86_64.compileModule(a, &product.module, .native);
        const bytes = try elf64.emitExecutable(a, &compiled, 0);
        const info = try elf64.validateElf64(bytes);
        const stub = bytes[info.text_offset..][0..16];
        try std.testing.expectEqual(@as(u8, 0xe8), stub[0]);
        try std.testing.expectEqual(16 + compiled.fn_byte_offsets.items[0], 5 + std.mem.readInt(u32, stub[1..5], .little));
        try std.testing.expectEqualSlices(u8, "\x48\x89\xc7\xb8\xe7\x00\x00\x00\x0f\x05", stub[5..15]);
        const payload = compiled.asBytes();
        try std.testing.expectEqualSlices(u8, payload, bytes[info.text_offset + 16 ..][0..payload.len]);
        if (comptime @import("builtin").cpu.arch == .x86_64 and @import("builtin").os.tag != .windows) {
            var jit = try @import("../../codegen/jit.zig").JitArena.load(a, &compiled);
            defer jit.deinit();
            const run = try jit.getFn(*const fn () callconv(.c) i32, 0);
            try std.testing.expectEqual(row[1], run());
        }
    }
}
