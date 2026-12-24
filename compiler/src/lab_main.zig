//! `lab PROGRAM OUT [--without PASS,...] [--choices FILE] [--left FILE] [--panics end]`: optimizes a program that
//! `blaze build --opt speed --freeze PROGRAM` wrote, and makes its executable. `--left` writes why each call is still one.
//! `lab names PROGRAM` prints the functions by number. Nothing before the optimizer is in this program, so building it takes seconds.
const std = @import("std");
const frozen = @import("codegen/frozen.zig");
const native = @import("codegen/native.zig");
const opt = @import("ir/opt.zig");
const choices = opt.choices;
const passes = opt.passes;
const symbols = @import("rust/mono/symbols.zig");

pub fn main(init: std.process.Init) !u8 {
    const a = std.heap.smp_allocator;
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    if (args.len < 3) return usage();
    if (std.mem.eql(u8, args[1], "names")) {
        const program = try load(init.io, a, args[2]);
        var out: std.Io.Writer.Allocating = .init(a);
        for (program.symbols, program.module.functions.items, 0..) |name, f, i| try out.writer.print("{d}\t{d}\t{s}\n", .{ i, f.insts.len, name });
        try std.Io.File.stdout().writeStreamingAll(init.io, out.written());
        return 0;
    }
    var left: ?[]const u8 = null;
    var ends = false;
    var found: std.ArrayList(choices.Left) = .empty;
    var i: usize = 3;
    while (i < args.len) : (i += 2) {
        if (i + 1 == args.len) return usage();
        const value = args[i + 1];
        switch (std.meta.stringToEnum(enum { @"--without", @"--choices", @"--left", @"--panics" }, args[i]) orelse return usage()) {
            .@"--without" => passes.left_out = passes.parse(value) orelse return error.UnknownPass,
            .@"--choices" => {
                var bad: []const u8 = "";
                choices.read(a, try std.Io.Dir.cwd().readFileAlloc(init.io, value, a, .unlimited), &bad) catch |err| {
                    std.debug.print("no choice: {s}\n", .{bad});
                    return err;
                };
            },
            .@"--panics" => ends = std.mem.eql(u8, value, "end") or return usage(),
            .@"--left" => {
                left = value;
                choices.left = &found;
            },
        }
    }
    const program = try load(init.io, a, args[1]);
    // The columns are the file's: an arena never gives them back.
    if (ends) try opt.dropPads(init.arena.allocator(), &program.module);
    var hits: usize = 0;
    var image = try native.build(a, init.io, null, program.target, &program.module, &hits, .{ .goal = .speed, .name = program.name });
    switch (image) {
        inline else => |*machine| machine.names = try symbols.expanded(a, program.symbols, machine.fn_byte_offsets.items.len),
    }
    if (image == .aarch64_macos) image.aarch64_macos.libraries = program.libraries;
    try image.write(a, init.io, args[2], program.entry, program.name);
    if (left) |path| {
        var out: std.Io.Writer.Allocating = .init(a);
        for (found.items) |c| try out.writer.print("{d}\t{d}\t{t}\t{d}\t{d}\n", .{ c.caller, c.callee, c.why, c.cost, c.limit });
        try std.Io.Dir.cwd().writeFile(init.io, .{ .sub_path = path, .data = out.written() });
    }
    return 0;
}

fn usage() u8 {
    std.debug.print("usage: lab PROGRAM OUT [--without PASS,...] [--choices FILE] [--left FILE] [--panics end]\n       lab names PROGRAM\n", .{});
    return 2;
}

fn load(io: std.Io, a: std.mem.Allocator, path: []const u8) !*frozen.Program {
    return frozen.read(io, a, path) catch |err| {
        if (err == error.OtherImage) std.debug.print("{s} is from a compiler with other instructions: write it again\n", .{path});
        return err;
    };
}
