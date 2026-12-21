const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const a = std.testing.allocator;
const Builder = ssa.SsaBuilder;

pub fn builder(name: []const u8) !Builder {
    var b = try Builder.init(a, name, &.{.u64}, .u64);
    errdefer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    return b;
}

pub fn sumTo() !ssa.Function {
    var b = try builder("sum_to");
    defer b.deinit();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    try b.writeVar(0, 0, try b.param(0));
    try b.writeVar(1, 0, zero);
    try b.jump(head);
    b.switchToBlock(head);
    const n = try b.readVar(0, head);
    const total = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ne, n, zero), body, done);
    try b.sealBlock(body);
    b.switchToBlock(body);
    try b.writeVar(0, body, try b.sub(n, one));
    try b.writeVar(1, body, try b.add(total, n));
    try b.jump(head);
    try b.sealBlock(head);
    try b.sealBlock(done);
    b.switchToBlock(done);
    try b.ret(total);
    return b.finish();
}

pub fn has(bytes: []const u8, pattern: []const u8) bool {
    return std.mem.indexOf(u8, bytes, pattern) != null;
}
