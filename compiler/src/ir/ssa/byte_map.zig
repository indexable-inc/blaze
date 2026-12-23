//! One in-place byte traversal. Callers prove the range and independence,
//! then emit invariant operands in the entry block before finish.
const std = @import("std");
const ssa = @import("mod.zig");
const Builder = ssa.SsaBuilder;
pub const Step = struct { op: ssa.Op, operand: ssa.ValueId };

pub fn start(a: std.mem.Allocator, f: *const ssa.Function) !Builder {
    var b = try Builder.define(a, f.name, f.signature());
    errdefer b.deinit();
    b.attrs = f.attrs;
    const pre = try b.createBlock();
    b.switchToBlock(pre);
    try b.sealBlock(pre);
    return b;
}

/// Each step must commute with truncation to a byte.
pub fn finish(b: *Builder, f: *const ssa.Function, base: ssa.ValueId, len: ssa.ValueId, steps: []const Step) !ssa.Function {
    const pre = b.current_block;
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const one = try b.constU64(1);
    try b.writeVar(0, pre, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const addr = try b.gep(base, i, 1);
    var value = try b.load8(addr, 0);
    for (steps) |step| value = try b.binop(step.op, .u64, value, step.operand);
    try b.store8(addr, value, 0);
    try b.writeVar(0, body, try b.add(i, one));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    try b.ret(null);
    var result = try b.finish();
    result.param_noalias_mask = f.param_noalias_mask;
    result.profile_count = f.profile_count;
    return result;
}
