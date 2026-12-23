//! Select ISA-independent arithmetic over SSA virtual registers.
const mir = @import("mfunc.zig");
const ssa = @import("../ir/ssa/mod.zig");
const reg = mir.VReg.of;
const Op = ssa.Op;
const Function = ssa.Function;

pub fn alu(op: Op) ?mir.Op {
    return switch (op) {
        .add => .add,
        .sub => .sub,
        .bit_and => .and_,
        .bit_or => .orr,
        .bit_xor => .eor,
        else => null,
    };
}

pub fn float(f: *const Function, i: u32) ?mir.Inst {
    const fp: mir.Float = .{
        .op = switch (f.insts.items(.op)[i]) {
            .fadd => .add,
            .fsub => .sub,
            .fmul => .mul,
            .fdiv => .div,
            .fneg => .neg,
            .fsqrt => .sqrt,
            else => return null,
        },
        .bank = if (f.insts.items(.ty)[i] == .f32) .s else .d,
    };
    return .{ .op = .fp, .fp = fp, .lhs = reg(f.insts.items(.lhs)[i]), .rhs = switch (fp.op) {
        .neg, .sqrt => .zero,
        .add, .sub, .mul, .div => reg(f.insts.items(.rhs)[i]),
    } };
}
