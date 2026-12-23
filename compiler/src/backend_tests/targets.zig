const std = @import("std");
const testing = std.testing;
const ssa = @import("../ir/ssa/mod.zig");
const fixture = @import("fixture.zig");
const opt = @import("../ir/opt.zig");
const aarch64 = @import("../codegen/aarch64.zig");
const verify_packet = @import("../ir/verify_packet.zig");

fn sumLoop(mod: *ssa.Module, offset: u64) !void {
    var b = try fixture.builder("sum_to", &.{.u64});
    defer b.deinit();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const n = try b.param(0);
    const zero = try b.constU64(0);
    try b.writeVar(0, 0, zero);
    try b.writeVar(1, 0, zero);
    try b.jump(header);
    b.switchToBlock(header);
    const i = try b.readVar(0, header);
    const sum = try b.readVar(1, header);
    try b.branch(try b.cmp(.cmp_ne, i, n), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const next = try b.add(i, try b.constU64(1));
    try b.writeVar(0, body, next);
    try b.writeVar(1, body, try b.add(sum, next));
    try b.jump(header);
    try b.sealBlock(header);
    b.switchToBlock(done);
    try b.sealBlock(done);
    try b.ret(try b.add(sum, try b.constU64(offset)));
    _ = try mod.addFunction(testing.allocator, try b.finish());
    try opt.validateModule(testing.allocator, mod);
}
test "backend IXTV1 emission from SSA passes strict verifyPacket" {
    const gpa = testing.allocator;
    var mod: ssa.Module = .{};
    defer mod.deinit(gpa);
    try sumLoop(&mod, 0);
    const module = &mod;
    try testing.expectEqual(1, module.functions.items.len);
    var pre_fn = try verify_packet.cloneFunction(gpa, &module.functions.items[0]);
    defer pre_fn.deinit(gpa);
    _ = try opt.optimizeModule(gpa, module);
    try opt.validateModule(gpa, module);
    var compiled = try aarch64.compileModule(gpa, module, .sc_sfi_guard4g, .native());
    defer compiled.deinit(gpa);
    const fn_words = compiled.words.items[compiled.fn_byte_offsets.items[0] / 4 .. compiled.code_words];
    const verified = try @import("sandbox.zig").verifyScSfiGuard4gWords(fn_words);
    try testing.expect(verified.backedges >= 1);
    const packet = try verify_packet.emitFromSsa(gpa, &pre_fn, &module.functions.items[0], fn_words, 16);
    defer gpa.free(packet);
    const summary = try verify_packet.verifyPacket(packet);
    try testing.expect(std.mem.eql(u8, packet[0..5], "IXTV1"));
    try testing.expectEqual(1, summary.version);
    try testing.expectEqual(1, summary.isa);
    try testing.expectEqual(1, summary.flags);
    try testing.expect(summary.pre_blocks >= 1);
    try testing.expect(summary.post_blocks >= 1);
    try testing.expectEqual(fn_words.len * 4, summary.code_len);
}

const x86_64 = @import("../codegen/x86_64.zig");

fn buildChoice(a: std.mem.Allocator) !ssa.Function {
    var b = try ssa.SsaBuilder.init(a, "choice", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const zero = try b.constU64(0);
    try b.branch(try b.cmp(.cmp_ne, x, zero), left, right);
    b.switchToBlock(left);
    try b.writeVar(0, left, try b.add(x, zero));
    try b.jump(join);
    b.switchToBlock(right);
    try b.writeVar(0, right, try b.constU64(7));
    try b.jump(join);
    // Leave the join open so finish has to place the phi and remap both edges.
    b.switchToBlock(join);
    try b.ret(try b.readVar(0, join));
    return b.finish();
}

fn optimizeChoice(a: std.mem.Allocator) !void {
    var f = try buildChoice(a);
    defer f.deinit(a);
    try opt.validateFunc(a, &f, null);
    try testing.expectEqual(2, f.phi_incomings.items.len);
    const before = f.instCount();
    _ = try opt.optimizeFunc(a, &f);
    try opt.validateFunc(a, &f, null);
    try testing.expect(f.instCount() < before);
}

test "SSA construction, validation and optimization propagate every allocation failure" {
    try testing.checkAllAllocationFailures(testing.allocator, optimizeChoice, .{});
}

fn emitArm(a: std.mem.Allocator, module: *const ssa.Module) !void {
    var image = try aarch64.compileModule(a, module, .native, .{});
    defer image.deinit(a);
    try testing.expect(image.code_words > 0);
    try testing.expectEqual(module.functions.items.len, image.unwind.entries.len);
}

fn emitX86(a: std.mem.Allocator, module: *const ssa.Module) !void {
    var image = try x86_64.compileModule(a, module, .native);
    defer image.deinit(a);
    try testing.expect(image.code_len > 0);
    try testing.expectEqual(module.functions.items.len, image.unwind.entries.len);
}

test "native code and unwind tables propagate every allocation failure" {
    const a = testing.allocator;
    var module: ssa.Module = .{};
    defer module.deinit(a);
    {
        var f = try buildChoice(a);
        errdefer f.deinit(a);
        module.personality = try module.addFunction(a, f);
    }
    _ = try module.addGlobal(a, "data", 4);
    _ = try module.internExternSym(a, "external");
    try opt.validateModule(a, &module);
    try testing.checkAllAllocationFailures(a, emitArm, .{&module});
    try testing.checkAllAllocationFailures(a, emitX86, .{&module});
}

test "backend x86_64-sfi compiles a loop to SfiX86_64_v1_Strict and IXTV1 isa=2" {
    const gpa = testing.allocator;
    var mod: ssa.Module = .{};
    defer mod.deinit(gpa);
    try sumLoop(&mod, 7);
    const module = &mod;
    try testing.expectEqual(1, module.functions.items.len);
    var pre = try verify_packet.cloneFunction(gpa, &module.functions.items[0]);
    defer pre.deinit(gpa);
    _ = try opt.optimizeModule(gpa, module);
    try opt.validateModule(gpa, module);
    var compiled = try x86_64.compileModule(gpa, module, .sfi_x86_64_v1_strict);
    defer compiled.deinit(gpa);
    const code = compiled.functionBytes(0);
    try testing.expectEqualSlices(u8, code, compiled.asBytes());
    const packet = try x86_64.emitIxtv1Packet(gpa, &pre, &module.functions.items[0], code, compiled.fn_frame_sizes.items[0]);
    defer gpa.free(packet);
    const summary = try x86_64.verifyIxtv1Packet(packet);
    try testing.expectEqual(2, summary.isa);
    try testing.expectEqual(1, summary.flags);
    try testing.expect(summary.code_len > 0);
    try testing.expectEqual(code.len, summary.code_len);
    try testing.expect(std.mem.endsWith(u8, packet, code));
}

test "backend x86_64-windows links a Win64 entry point" {
    const gpa = testing.allocator;
    var mod: ssa.Module = .{};
    defer mod.deinit(gpa);
    var b = try fixture.builder("main", &.{});
    defer b.deinit();
    try b.ret(try b.mul(try b.constU64(6), try b.constU64(7)));
    const main = try mod.addFunction(gpa, try b.finish());
    _ = try opt.optimizeModule(gpa, &mod);
    try opt.validateModule(gpa, &mod);
    var compiled = try x86_64.compileModule(gpa, &mod, .native_windows);
    defer compiled.deinit(gpa);
    const pe = try @import("../codegen/pe_coff.zig").emitLinkedPe(gpa, .{ .code = compiled.functionBytes(main) });
    defer gpa.free(pe);
    try testing.expect(std.mem.startsWith(u8, pe, "MZ"));
}
