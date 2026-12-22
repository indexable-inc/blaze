//! Value renumbering for SSA rewrites. Block IDs and side-table offsets are
//! deliberately separate namespaces, even when they occupy operand fields.
const ssa = @import("../ssa/mod.zig");

inline fn value(map: []const ssa.ValueId, id: ssa.ValueId) ssa.ValueId {
    return if (id == ssa.NONE) ssa.NONE else map[id];
}

pub fn operands(inst: *ssa.Inst, map: []const ssa.ValueId) void {
    switch (inst.op) {
        .phi, .call, .syscall => {},
        .call_indirect => inst.aux = value(map, inst.aux),
        .const_u64, .param, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .thread_addr, .argument_area, .stack_alloc, .block, .trap, .jump, .unwind, .caught, .atomic_fence, .nop => {},
        .add,
        .sub,
        .mul,
        .umulh,
        .adds_c,
        .subs_b,
        .udiv,
        .sdiv,
        .urem,
        .bit_and,
        .bit_or,
        .bit_xor,
        .shl,
        .lsr,
        .asr,
        .cmp_eq,
        .cmp_ne,
        .cmp_lt,
        .cmp_le,
        .cmp_ult,
        .cmp_ule,
        .fadd,
        .fsub,
        .fmul,
        .fdiv,
        .fcmp_eq,
        .fcmp_ne,
        .fcmp_lt,
        .fcmp_le,
        .store8,
        .store16,
        .store32,
        .store64,
        .gep,
        .sfi_store8,
        .sfi_store64,
        .atomic_store,
        .atomic_rmw_add,
        .atomic_rmw_sub,
        .atomic_rmw_xchg,
        .atomic_rmw_and,
        .atomic_rmw_or,
        .atomic_rmw_xor,
        => {
            inst.lhs = value(map, inst.lhs);
            inst.rhs = value(map, inst.rhs);
        },
        .select, .atomic_cas, .memchr => {
            inst.lhs = value(map, inst.lhs);
            inst.rhs = value(map, inst.rhs);
            inst.aux = value(map, inst.aux);
        },
        .atomic_load, .load8, .load16, .load32, .load64, .sfi_load8, .sfi_load64, .reinterpret, .float_resize, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy => {
            inst.lhs = value(map, inst.lhs);
        },
    }
}

pub fn values(func: *ssa.Function, map: []const ssa.ValueId) void {
    for (0..func.insts.len) |i| {
        var inst = func.insts.get(i);
        operands(&inst, map);
        func.insts.set(i, inst);
    }
    for (func.call_args.items) |*arg| arg.* = value(map, arg.*);
    for (func.phi_incomings.items) |*inc| inc.value = value(map, inc.value);
}

/// Scan sparse function edges a vector at a time, preserving instruction order.
pub const Edges = struct {
    ops: []const ssa.Op,
    cursor: usize = 0,

    pub inline fn next(self: *Edges, comptime pointers: bool) ?usize {
        const V = @Vector(16, u8);
        while (self.cursor + 16 <= self.ops.len) {
            const v: V = @bitCast(self.ops[self.cursor..][0..16].*);
            const calls = v == @as(V, @splat(@backingInt(ssa.Op.call)));
            const hit = if (pointers) calls | (v == @as(V, @splat(@backingInt(ssa.Op.fn_ptr)))) else calls;
            if (@reduce(.Or, hit)) break;
            self.cursor += 16;
        }
        while (self.cursor < self.ops.len) {
            const i = self.cursor;
            self.cursor += 1;
            if (self.ops[i] == .call or (pointers and self.ops[i] == .fn_ptr)) return i;
        }
        return null;
    }
};
