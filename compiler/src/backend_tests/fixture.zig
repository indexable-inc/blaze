const std = @import("std");
const testing = std.testing;
const ssa = @import("../ir/ssa/mod.zig");
const harness = @import("../e2e_tests.zig");
const jit = @import("../codegen/jit.zig");
const SsaBuilder = ssa.SsaBuilder;
const Module = ssa.Module;
const IrType = ssa.IrType;

pub fn builder(name: []const u8, params: []const IrType) !SsaBuilder {
    var b = try SsaBuilder.init(testing.allocator, name, params, .u64);
    errdefer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    return b;
}

pub fn load(mod: *Module) !jit.JitArena {
    const allocator = testing.allocator;
    var compiled = try harness.compileNative(allocator, mod);
    defer compiled.deinit(allocator);
    try harness.requireArmJit();
    return jit.JitArena.load(allocator, &compiled);
}
