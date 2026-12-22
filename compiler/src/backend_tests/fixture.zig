const std = @import("std");
const testing = std.testing;
const ssa = @import("../ir/ssa/mod.zig");
const opt = @import("../ir/opt.zig");
const aarch64 = @import("../codegen/aarch64.zig");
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
    var compiled = try compileNative(allocator, mod);
    defer compiled.deinit(allocator);
    try requireArmJit();
    return jit.JitArena.load(allocator, &compiled);
}

pub fn requireArmJit() error{SkipZigTest}!void {
    if (!jit.arm_host) return error.SkipZigTest;
}

pub fn requireAppleSilicon() error{SkipZigTest}!void {
    if (!@import("../codegen/executable_memory.zig").live) return error.SkipZigTest;
}

pub fn checkExit(argv: []const []const u8, expected: u8) !void {
    const gpa = testing.allocator;
    const result = try std.process.run(gpa, testing.io, .{ .argv = argv });
    defer gpa.free(result.stdout);
    defer gpa.free(result.stderr);
    errdefer std.debug.print("{s} failed: stdout={s} stderr={s}\n", .{ argv[0], result.stdout, result.stderr });
    try testing.expectEqual(std.process.Child.Term{ .exited = expected }, result.term);
}

pub fn checkSignature(path: []const u8) !void {
    try checkExit(&.{ "codesign", "--verify", "--strict", path }, 0);
}

pub fn compileNative(gpa: std.mem.Allocator, module: *Module) !aarch64.CompiledModule {
    try optimize(gpa, module);
    return aarch64.compileModule(gpa, module, .native, .native());
}

fn optimize(gpa: std.mem.Allocator, module: *Module) !void {
    try opt.validateModule(gpa, module);
    _ = try opt.optimizeModule(gpa, module);
    try opt.validateModule(gpa, module);
}

pub fn verifyImage(path: []const u8, expected: u8) !void {
    try checkSignature(path);
    try checkExit(&.{path}, expected);
}
