const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");

fn bits(t: ssa.IrType) u8 {
    return if (t == .ptr or t == .u64) 64 else 32;
}

const Writer = struct {
    a: std.mem.Allocator,
    f: *const ssa.Function,
    out: std.ArrayList(u8) = .empty,

    fn line(w: *Writer, comptime fmt: []const u8, args: anytype) !void {
        try w.out.print(w.a, fmt ++ "\n", args);
    }

    fn size(w: *Writer, x: u32) u8 {
        return bits(w.f.insts.items(.ty)[x]);
    }

    // Convert mixed-width operands explicitly (load32 produces a zero-extended u64).
    fn operand(w: *Writer, x: u32, n: u8, r: u8) !void {
        if (w.size(x) == n) {
            try w.line(" mov.b{d} %r{d}_{d}, %v{d};", .{ n, n, r, x });
        } else {
            try w.line(" cvt.u{d}.u{d} %r{d}_{d}, %v{d};", .{ n, w.size(x), n, r, x });
        }
    }

    // Parallel phi copies preserve cycles across a backedge.
    fn edge(w: *Writer, from: u32, to: u32) !void {
        const b = w.f.blocks.items[to];
        for (0..2) |pass| {
            for (b.inst_start..b.inst_end) |id| {
                const i = w.f.insts.get(id);
                if (i.op == .block) continue;
                if (i.op != .phi) break;
                if (pass == 1) {
                    try w.line(" mov.b{d} %v{d}, %t{d};", .{ bits(i.ty), id, id });
                } else {
                    for (w.f.phiArgsOf(id)) |arg| {
                        if (arg.block != from) continue;
                        try w.line(" mov.b{d} %t{d}, %v{d};", .{ bits(i.ty), id, arg.value });
                        break;
                    } else return error.UnsupportedGpuOp;
                }
            }
        }
        try w.line(" bra BB{d};", .{to});
    }

    fn emitInst(w: *Writer, id: usize, inst: ssa.Inst, block: u32) !void {
        const first_operand = inst.lhs;
        const second_operand = inst.rhs;
        const third_operand = inst.aux;
        const bit_width = bits(inst.ty);
        switch (inst.op) {
            .block => try w.line("BB{d}:", .{third_operand}),
            .ret => try w.line(" ret;", .{}),
            .phi, .nop => {},
            .jump => try w.edge(block, third_operand),
            .branch => {
                try w.line(" setp.ne.u{d} %p, %v{d}, 0;\n @!%p bra False{d};", .{
                    w.size(first_operand),
                    first_operand,
                    id,
                });
                try w.edge(block, second_operand);
                try w.line("False{d}:", .{id});
                try w.edge(block, third_operand);
            },
            .param => if (inst.ty == .ptr)
                try w.line(" ld.param.u64 %v{d}, [arg{d}];", .{ id, third_operand })
            else
                try w.line(
                    " mov.u32 %r32_0, %ctaid.x;\n mov.u32 %r32_1, %ntid.x;\n mov.u32 %v{d}, %tid.x;\n mad.lo.u32 %v{d}, %r32_0, %r32_1, %v{d};",
                    .{ id, id, id },
                ),
            .const_u64 => try w.line(" mov.b{d} %v{d}, {d};", .{
                bit_width,
                id,
                if (bit_width == 64) inst.constVal() else first_operand,
            }),
            .copy => try w.line(" mov.b{d} %v{d}, %v{d};", .{ bit_width, id, first_operand }),
            .gep => {
                // Keep a 32-bit lane index in its original register. The wide
                // product preserves byte offsets beyond the first 4 GiB.
                const mnemonic = if (w.size(second_operand) == 32) "mad.wide.u32" else "mad.lo.u64";
                try w.line(" {s} %v{d}, %v{d}, {d}, %v{d};", .{
                    mnemonic,
                    id,
                    second_operand,
                    third_operand,
                    first_operand,
                });
            },
            .load8, .load32, .load64 => try w.line(" ld.global.u{d} %v{d}, [%v{d}+{d}];", .{
                @as(u8, if (inst.op == .load8) 8 else if (inst.op == .load32) 32 else 64),
                id,
                first_operand,
                second_operand,
            }),
            .store8, .store32, .store64 => try w.line(" st.global.u{d} [%v{d}+{d}], %v{d};", .{
                @as(u8, if (inst.op == .store8) 8 else if (inst.op == .store32) 32 else 64),
                first_operand,
                third_operand,
                second_operand,
            }),
            .select => {
                try w.operand(second_operand, bit_width, 0);
                try w.operand(third_operand, bit_width, 1);
                try w.line(" setp.ne.u{d} %p, %v{d}, 0;\n selp.b{d} %v{d}, %r{d}_0, %r{d}_1, %p;", .{
                    w.size(first_operand),
                    first_operand,
                    bit_width,
                    id,
                    bit_width,
                    bit_width,
                });
            },
            .add,
            .sub,
            .mul,
            .umulh,
            .smulh,
            .udiv,
            .sdiv,
            .urem,
            .bit_and,
            .bit_or,
            .bit_xor,
            .fadd,
            .fsub,
            .fmul,
            .fdiv,
            .shl,
            .lsr,
            .asr,
            => {
                const mnemonic: []const u8 = switch (inst.op) {
                    .add => "add.u",
                    .sub => "sub.u",
                    .mul => "mul.lo.u",
                    .umulh => "mul.hi.u",
                    .smulh => "mul.hi.s",
                    .udiv => "div.u",
                    .sdiv => "div.s",
                    .urem => "rem.u",
                    .bit_and => "and.b",
                    .bit_or => "or.b",
                    .bit_xor => "xor.b",
                    .fadd => "add.rn.f",
                    .fsub => "sub.rn.f",
                    .fmul => "mul.rn.f",
                    .fdiv => "div.rn.f",
                    .shl => "shl.b",
                    .lsr => "shr.u",
                    .asr => "shr.s",
                    else => unreachable,
                };
                const shift = inst.op == .shl or inst.op == .lsr or inst.op == .asr;
                const m = if (shift) @as(u8, 32) else bit_width;
                try w.operand(first_operand, bit_width, 0);
                try w.operand(second_operand, m, 1);
                if (shift) try w.line(" and.b32 %r32_1, %r32_1, {d};", .{bit_width - 1});
                try w.line(" {s}{d} %v{d}, %r{d}_0, %r{d}_1;", .{ mnemonic, bit_width, id, bit_width, m });
            },
            .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => {
                const mnemonic: []const u8 = switch (inst.op) {
                    .cmp_eq => "eq.u",
                    .cmp_ne => "ne.u",
                    .cmp_lt => "lt.s",
                    .cmp_le => "le.s",
                    .cmp_ult => "lt.u",
                    .cmp_ule => "le.u",
                    .fcmp_eq => "eq.f",
                    .fcmp_ne => "neu.f",
                    .fcmp_lt => "lt.f",
                    .fcmp_le => "le.f",
                    else => unreachable,
                };
                try w.operand(second_operand, w.size(first_operand), 1);
                try w.line(" setp.{s}{d} %p, %v{d}, %r{d}_1;\n selp.u{d} %v{d}, 1, 0, %p;", .{
                    mnemonic,
                    w.size(first_operand),
                    first_operand,
                    w.size(first_operand),
                    bit_width,
                    id,
                });
            },
            .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => {
                const mnemonic: []const u8 = switch (inst.op) {
                    .fneg => "neg.f64",
                    .fsqrt => "sqrt.rn.f64",
                    .u64_to_f64 => "cvt.rn.f64.u64",
                    .i64_to_f64 => "cvt.rn.f64.s64",
                    .f64_to_u64 => "cvt.rzi.u64.f64",
                    .f64_to_i64 => "cvt.rzi.s64.f64",
                    else => unreachable,
                };
                try w.line(" {s} %v{d}, %v{d};", .{ mnemonic, id, first_operand });
            },
            .atomic_fence => if (inst.aux > @backingInt(ssa.Barrier.Kind.compiler))
                return error.UnsupportedGpuOp
            else
                try w.line(" fence.sc.gpu;", .{}),
            .atomic_load => try w.line(" ld.acquire.gpu.global.u{d} %v{d}, [%v{d}];", .{
                if (inst.ty == .u8) @as(u8, 8) else bit_width, id,
                first_operand,
            }),
            .atomic_store => {
                try w.operand(second_operand, bit_width, 0);
                try w.line(" st.release.gpu.global.u{d} [%v{d}], %r{d}_0;", .{
                    if (inst.ty == .u8) @as(u8, 8) else bit_width, first_operand,
                    bit_width,
                });
                return;
            },
            .atomic_cas => {
                if (inst.ty == .u8) return error.UnsupportedGpuOp;
                try w.operand(second_operand, bit_width, 0);
                try w.operand(third_operand, bit_width, 1);
                try w.line(" atom.acq_rel.gpu.global.cas.b{d} %v{d}, [%v{d}], %r{d}_0, %r{d}_1;", .{
                    bit_width,
                    id,
                    first_operand,
                    bit_width,
                    bit_width,
                });
            },
            .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor => {
                if (inst.ty == .u8) return error.UnsupportedGpuOp;
                const mnemonic: []const u8 = switch (inst.op) {
                    .atomic_rmw_add, .atomic_rmw_sub => "add.u",
                    .atomic_rmw_xchg => "exch.b",
                    .atomic_rmw_and => "and.b",
                    .atomic_rmw_or => "or.b",
                    .atomic_rmw_xor => "xor.b",
                    else => unreachable,
                };
                try w.operand(second_operand, bit_width, 0);
                if (inst.op == .atomic_rmw_sub) {
                    try w.line(" neg.s{d} %r{d}_0, %r{d}_0;", .{ bit_width, bit_width, bit_width });
                }
                try w.line(" atom.acq_rel.gpu.global.{s}{d} %v{d}, [%v{d}], %r{d}_0;", .{
                    mnemonic,
                    bit_width,
                    id,
                    first_operand,
                    bit_width,
                });
            },
            else => return error.UnsupportedGpuOp,
        }
        if (inst.ty == .u8) try w.line(" and.b32 %v{d}, %v{d}, 255;", .{ id, id });
    }
};

pub fn emit(a: std.mem.Allocator, f: *const ssa.Function) ![]u8 {
    var w = Writer{ .a = a, .f = f };
    errdefer w.out.deinit(a);
    try w.line(".version 8.4\n.target sm_90\n.address_size 64\n.visible .entry {s}(", .{f.name});
    for (0..f.param_count - 1) |id| {
        try w.line(" .param .u64 arg{d}{s}", .{ id, if (id + 2 == f.param_count) "" else "," });
    }
    try w.line(") {{\n .reg .pred %p;\n .reg .b32 %r32_0, %r32_1;\n .reg .b64 %r64_0, %r64_1;", .{});
    for (f.insts.items(.op), 0..) |op, id| {
        const t = f.insts.items(.ty)[id];
        if (t != .void) try w.line(" .reg .b{d} %v{d};", .{ bits(t), id });
        if (op == .phi) try w.line(" .reg .b{d} %t{d};", .{ bits(t), id });
    }
    var block: u32 = 0;
    for (0..f.instCount()) |id| {
        const i = f.insts.get(id);
        if (i.op == .block) block = i.aux;
        try w.emitInst(id, i, block);
    }
    try w.line("}}", .{});
    return w.out.toOwnedSlice(a);
}
