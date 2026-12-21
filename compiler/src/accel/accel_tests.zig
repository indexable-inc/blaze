const std = @import("std");

pub const lazy_trampoline = @import("lazy_trampoline.zig");
pub const inproc_sfi_exec = @import("inproc_sfi_exec.zig");
pub const binary_ast = @import("binary_ast.zig");
pub const speculative_daemon = @import("speculative_daemon.zig");

test "all acceleration module unit tests" {
    std.testing.refAllDecls(@This());
    std.testing.refAllDecls(lazy_trampoline);
    std.testing.refAllDecls(inproc_sfi_exec);
    std.testing.refAllDecls(binary_ast);
    std.testing.refAllDecls(speculative_daemon);
}

test "acceleration suite end-to-end summary" {
    const bench = try lazy_trampoline.runBenchmark(std.testing.allocator, std.testing.io);
    try std.testing.expectEqual(920, bench.result);
    try std.testing.expectEqual(40, bench.compiled_cold);
    try std.testing.expectEqual(40, bench.compiled_warm);

    const sfi = inproc_sfi_exec;
    try std.testing.expectError(error.ForbiddenInstruction, sfi.verifySfiStrict(&.{0xd4000001})); // svc #0
    try std.testing.expectError(error.ForbiddenRegisterClobber, sfi.verifySfiStrict(&.{0xd2800032})); // movz x18, #1

    var engine = try sfi.SfiEngine.init();
    defer engine.deinit();
    var storage: [128]u32 = undefined;
    var guest = sfi.SfiBuilder{ .storage = &storage };
    const msg = "hello from in-daemon SFI\n";
    try guest.emit(0xd503245f); // bti c
    for (msg, 0..) |byte, i| try guest.storeByte(@intCast(i), byte);
    try guest.movz(0, 1);
    try guest.movz(1, 0);
    try guest.movz(2, msg.len);
    try guest.emit(0xd63f0320); // blr x25 (host write)
    try guest.movz(0, 42);
    try guest.emit(0xd61f0300); // br x24 (exit)
    const result = try engine.execute(guest.words(), 1);
    try std.testing.expectEqual(42, result.exit_code);
    try std.testing.expectEqualStrings(msg, result.stdout);

    const allocator = std.testing.allocator;
    var ast = binary_ast.AstBuilder.init(allocator);
    defer ast.deinit();
    const name = try ast.internString("answer");
    const value = try ast.addNode(.int_lit, 42, 0, 0);
    const stmt = try ast.addNode(.return_stmt, value, 0, 0);
    const body = try ast.addNode(.block, stmt, 1, 0);
    _ = try ast.addNode(.fn_decl, name, body, 0);
    const bytes = try ast.serialize(allocator, 1);
    defer allocator.free(bytes);
    const view = try binary_ast.MappedAstSlab.fromSliceVerified(bytes);
    const rust = try binary_ast.emitRustAlloc(allocator, view);
    defer allocator.free(rust);
    try std.testing.expectEqualStrings("fn answer() -> i64 {\n    return 42;\n}\n", rust);

    try std.testing.expectEqual(16, @sizeOf(speculative_daemon.RpcResponse));
}
