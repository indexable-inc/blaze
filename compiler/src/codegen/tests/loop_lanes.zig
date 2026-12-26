//! Loops in lanes as machine code of this CPU do what the interpreter says the loops do turn by turn.
const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../../ir/ssa/mod.zig");
const testing = @import("../../ir/opt.zig").testing;
const JitArena = @import("../jit.zig").JitArena;
const loops = testing.random_loops;

test "machine code does in lanes what random loops do turn by turn" {
    const x86 = builtin.cpu.arch == .x86_64;
    if (!(if (x86) builtin.os.tag == .linux or builtin.os.tag.isDarwin() else @import("../jit.zig").arm_host)) {
        return error.SkipZigTest;
    }
    if (x86 and !@import("../x86_64.zig").VECTOR_VALUES) return error.SkipZigTest;
    const a = std.testing.allocator;
    const number = try ssa.testing.random.number("BLAZE_RANDOM_SEEDS") orelse 300;
    var made: usize = 0;
    for (0..number) |seed| {
        errdefer std.debug.print("random loop {d}\n", .{seed});
        var m = try loops.program(a, seed);
        defer m.deinit(a);
        const inputs = loops.inputs(seed);
        var want: [inputs.len]?loops.Outcome = undefined;
        for (inputs, &want) |input, *o| o.* = try loops.outcome(a, &m, input);
        if (!try testing.loop_lanes.run(a, &m.functions.items[0], a)) continue;
        made += 1;
        // Half of them as the emitter wrote them, and half as the other passes leave them.
        if (seed % 2 == 0) _ = try @import("../../ir/opt.zig").optimizeModule(a, &m);
        const x86_mod = @import("../x86_64.zig");
        const arm_mod = @import("../aarch64.zig");
        const x86_cpus = [_]x86_mod.CpuFeatures{ .{}, .native() };
        const rounds: usize = if (x86) x86_cpus.len else 1;
        for (0..rounds) |round| {
            var code = if (x86)
                try x86_mod.compileModuleFor(a, &m, .native, x86_cpus[round])
            else
                try arm_mod.compileModule(a, &m, .native, .native());
            defer code.deinit(a);
            var image = try JitArena.load(a, &code);
            defer image.deinit();
            const entry = try image.getFn(*const fn (*anyopaque, u64, u64, u64, u64) callconv(.c) u64, 0);
            for (inputs, want) |input, o| {
                const w = o orelse continue;
                errdefer std.debug.print("with {any} (round {d})\n", .{ input, round });
                var object: [loops.bytes]u8 align(16) = input.memory();
                try std.testing.expectEqual(w.returned, entry(&object, input.p, input.q, input.n, input.x));
                try std.testing.expectEqualSlices(u8, &w.mem, &object);
            }
        }
    }
    try std.testing.expect(made > number / 6);
}
