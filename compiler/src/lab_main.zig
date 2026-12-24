//! `lab PROGRAM OUT [--without PASS,...]`: optimizes a program that `blaze build --opt speed --freeze PROGRAM` wrote, and
//! makes its executable. Nothing before the optimizer is in this program, so building it takes seconds.
const std = @import("std");
const frozen = @import("codegen/frozen.zig");
const native = @import("codegen/native.zig");
const passes = @import("ir/opt.zig").passes;
const symbols = @import("rust/mono/symbols.zig");

pub fn main(init: std.process.Init) !u8 {
    const a = std.heap.smp_allocator;
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    if (args.len != 3 and !(args.len == 5 and std.mem.eql(u8, args[3], "--without"))) {
        std.debug.print("usage: lab PROGRAM OUT [--without PASS,...]\n", .{});
        return 2;
    }
    if (args.len == 5) passes.left_out = passes.parse(args[4]) orelse return error.UnknownPass;
    const program = frozen.read(init.io, a, args[1]) catch |err| {
        if (err == error.OtherImage) std.debug.print("{s} is from a compiler with other instructions: write it again\n", .{args[1]});
        return err;
    };
    var hits: usize = 0;
    var image = try native.build(a, init.io, null, program.target, &program.module, &hits, .{ .goal = .speed, .name = program.name });
    switch (image) {
        inline else => |*machine| machine.names = try symbols.expanded(a, program.symbols, machine.fn_byte_offsets.items.len),
    }
    if (image == .aarch64_macos) image.aarch64_macos.libraries = program.libraries;
    try image.write(a, init.io, args[2], program.entry, program.name);
    return 0;
}
