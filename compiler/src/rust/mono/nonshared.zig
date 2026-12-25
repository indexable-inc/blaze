//! What C programs find in the part of GNU's C library that a linker copies into each of them, `libc_nonshared.a`, and
//! not in the shared library: a program that imports one of these does not start. Each passes its arguments on to a
//! function that the shared library has, with the module that asks as the last one. A program itself is the module
//! zero, which GNU's own start files say too. Since 2.33 the shared library has `stat` and the others that were here
//! before.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const ty = @import("../types/ty.zig");
const assembly = @import("assembly.zig");

pub const Entry = struct {
    shared: []const u8,
    arguments: u8,
    /// How many zeros follow the arguments.
    zeros: u8,
};
const entries = std.StaticStringMap(Entry).initComptime(.{
    .{ "atexit", Entry{ .shared = "__cxa_atexit", .arguments = 1, .zeros = 2 } },
    .{ "at_quick_exit", Entry{ .shared = "__cxa_at_quick_exit", .arguments = 1, .zeros = 1 } },
    .{ "pthread_atfork", Entry{ .shared = "__register_atfork", .arguments = 3, .zeros = 1 } },
});

fn entryOf(import: ssa.Import) ?*const Entry {
    if (import.fromHost()) return null;
    if (import.library) |file| if (!std.mem.startsWith(u8, std.fs.path.basenamePosix(file), "libc.so")) return null;
    const name = std.mem.cutPrefix(u8, import.name, "\x01") orelse import.name;
    return &entries.kvs.values[entries.getIndex(name) orelse return null];
}

/// Gives the program its own copy of each that it imports and that no archive defined. After everything else that can
/// import something.
pub fn define(queue: anytype) !void {
    switch (queue.out.target orelse return) {
        .sysv, .aapcs64 => {},
        .win64, .apple_arm64, .wasm32 => return,
    }
    const module = &queue.out.module;
    for (0..module.extern_syms.items.len) |sym| {
        const entry = entryOf(try ssa.Import.parse(module.extern_syms.items[sym])) orelse continue;
        for (module.definitions.items) |d| {
            if (d.sym == sym) break;
        } else {
            const signature: ty.FnShape = .{ .term = try queue.ts.list(&.{.of(.ty, .unit)}) };
            const key = try assembly.registerMade(queue, .{ .nonshared = entry }, signature, 1);
            const id = queue.ids.get(key).?.id;
            try module.definitions.append(queue.a, .{
                .sym = @intCast(sym),
                .at = .{ .code = .{ .function = id, .offset = 0 } },
            });
            _ = try module.internExternSym(queue.a, entry.shared);
        }
    }
}

/// `shared` has its number since `define`.
pub fn lower(a: std.mem.Allocator, module: *const ssa.Module, entry: *const Entry) !ssa.Function {
    const words: [4]ssa.IrType = @splat(.u64);
    var b = try ssa.SsaBuilder.init(a, "", words[0..entry.arguments], .u32);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const sym: u32 = for (module.extern_syms.items, 0..) |name, i| {
        if (std.mem.eql(u8, name, entry.shared)) break @intCast(i);
    } else return error.InvalidSymbol;
    var all: [4]ssa.ValueId = undefined;
    for (all[0..entry.arguments], 0..) |*v, i| v.* = try b.param(@intCast(i));
    for (all[entry.arguments..][0..entry.zeros]) |*v| v.* = try b.constU64(0);
    try b.ret(try b.callIndirect(try b.externAddr(sym), .u32, all[0 .. entry.arguments + entry.zeros]));
    return b.finish();
}
