const std = @import("std");

pub const inproc_sfi_exec = @import("inproc_sfi_exec.zig");
pub const binary_ast = @import("binary_ast.zig");
pub const speculative_daemon = @import("speculative_daemon.zig");

test "all acceleration module unit tests" {
    std.testing.refAllDecls(@This());
    std.testing.refAllDecls(inproc_sfi_exec);
    std.testing.refAllDecls(binary_ast);
    std.testing.refAllDecls(speculative_daemon);
}

test "acceleration suite end-to-end summary" {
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
