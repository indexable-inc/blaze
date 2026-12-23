//! Straight-line scalar SSA. Parameters already have local indices. Give
//! each other value one local so calls execute once and in program order.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const wasm = @import("wasm.zig");
const Writer = wasm.Writer;
const Type = ssa.IrType;
const Inst = ssa.Inst;
const V = ssa.ValueId;

pub fn write(a: std.mem.Allocator, w: *Writer, module: *const ssa.Module, f: *const ssa.Function) !void {
    if (f.machine != null or f.convention != .system) return error.UnsupportedWasmFunction;
    if (f.insts.len > std.math.maxInt(u32) - @as(usize, f.param_count)) return error.WasmBodyTooLarge;
    const locals = try a.alloc(u32, f.insts.len);
    defer a.free(locals);
    @memset(locals, ssa.NONE);

    // Group locals by Wasm type. Number them only at definition, so that
    // a forward use cannot silently read a zero-initialized local.
    var counts: [4]u32 = @splat(0);
    for (f.insts.items(.op), f.insts.items(.ty)) |op, t| {
        if (op != .param and op.producesValue() and t != .void) counts[try group(t)] += 1;
    }
    try w.uleb(@intCast(counts.len - std.mem.countScalar(u32, &counts, 0)));
    var next: u32 = f.param_count;
    for (&counts, 0..) |*count, i| {
        if (count.* == 0) continue;
        try w.uleb(count.*);
        try w.byte(0x7f - @as(u8, @intCast(i)));
        const start = next;
        next += count.*;
        count.* = start;
    }

    const body = Body{ .w = w, .f = f, .module = module, .locals = locals };
    var id: ssa.BlockId = 0;
    // Acyclic jump chains need no Wasm control frame. Physical block
    // order need not be execution order.
    for (0..f.blocks.items.len) |_| {
        if (id >= f.blocks.items.len) return error.InvalidWasmBlock;
        const b = f.blocks.items[id];
        if (b.inst_end > f.insts.len or b.inst_end < 2 or b.inst_start > b.inst_end - 2 or
            f.insts.items(.op)[b.inst_start] != .block) return error.InvalidWasmBlock;
        // Block markers have no local. Reuse that slot to reject cycles
        // before emitting a second copy of a block.
        if (locals[b.inst_start] != ssa.NONE) return error.UnsupportedWasmControlFlow;
        locals[b.inst_start] = 0;
        for (b.inst_start + 1..b.inst_end - 1) |i| {
            const x = f.insts.get(i);
            if (x.op == .nop) continue;
            if (x.op == .param) {
                if (x.aux >= f.param_count or x.ty != f.param_types[x.aux]) return error.InvalidWasmParameter;
                locals[i] = x.aux;
                continue;
            }
            try body.emit(x);
            if (x.ty != .void) {
                const local = &counts[try group(x.ty)];
                locals[i] = local.*;
                local.* += 1;
                try w.byte(0x21); // local.set
                try w.uleb(locals[i]);
            }
        }
        const end = f.insts.get(b.inst_end - 1);
        switch (end.op.terminator() orelse return error.InvalidWasmBlock) {
            .jump => {
                id = end.aux;
                continue;
            },
            .ret => {
                if (f.ret_type != .void) try body.get(end.lhs, f.ret_type) else if (end.lhs != ssa.NONE) return error.InvalidWasmReturn;
            },
            .trap => try w.byte(0x00),
            .branch, .unwind => return error.UnsupportedWasmControlFlow,
        }
        return w.byte(0x0b);
    }
    return error.UnsupportedWasmControlFlow;
}

fn group(t: Type) !u8 {
    return 0x7f - try wasm.valueType(t);
}

const Body = struct {
    w: *Writer,
    module: *const ssa.Module,
    f: *const ssa.Function,
    locals: []const u32,

    fn typeOf(b: Body, v: V) !Type {
        if (v >= b.locals.len or b.locals[v] == ssa.NONE) return error.InvalidWasmOperand;
        return b.f.insts.items(.ty)[v];
    }

    fn get(b: Body, v: V, t: Type) !void {
        const actual = try b.typeOf(v);
        try b.w.byte(0x20); // local.get
        try b.w.uleb(b.locals[v]);
        if (try wasm.valueType(actual) == try wasm.valueType(t)) return;
        if ((actual == .i1 or actual == .u32) and t == .u64) return b.w.byte(0xad); // i64.extend_i32_u
        return error.WasmTypeMismatch;
    }

    fn emit(b: Body, x: Inst) !void {
        const w = b.w;
        if (x.ty == .void and x.op != .call) return error.UnsupportedWasmOperation;
        switch (x.op) {
            .const_u64 => {
                if (x.ty.isFloat()) {
                    var bytes: [8]u8 = undefined;
                    std.mem.writeInt(u64, &bytes, x.constVal(), .little);
                    try w.byte(if (x.ty == .f32) 0x43 else 0x44);
                    try w.slice(bytes[0..x.ty.byteWidth()]);
                } else if (x.ty == .u64) {
                    try w.byte(0x42);
                    try w.sleb(@bitCast(x.constVal()));
                } else {
                    try w.byte(0x41);
                    try w.sleb(@as(i32, @bitCast(x.lhs)));
                }
            },
            .copy => try b.get(x.lhs, x.ty),
            .select => {
                try b.get(x.rhs, x.ty);
                try b.get(x.aux, x.ty);
                const cond = try b.typeOf(x.lhs);
                if (!cond.isInt()) return error.WasmTypeMismatch;
                try b.get(x.lhs, cond);
                if (cond == .u64) try w.slice(&.{ 0x42, 0, 0x52 }); // i64.ne 0
                try w.byte(0x1b);
            },
            .call => {
                if (x.aux >= b.module.functions.items.len) return error.InvalidWasmCall;
                const target = &b.module.functions.items[x.aux];
                const args = b.f.call_args.items;
                if (x.ty != target.ret_type or x.rhs != target.param_count or
                    x.lhs > args.len or x.rhs > args.len - x.lhs) return error.InvalidWasmCall;
                for (args[x.lhs..][0..x.rhs], 0..) |arg, i| try b.get(arg, target.param_types[i]);
                try w.byte(0x10);
                try w.uleb(x.aux);
            },
            .add, .sub, .mul, .udiv, .sdiv, .urem, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .adds_c, .subs_b => try b.integer(x),
            .fadd, .fsub, .fmul, .fdiv, .fneg, .fsqrt, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => try b.floating(x),
            .reinterpret, .float_resize, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => try b.convert(x),
            .block, .jump, .branch, .ret, .trap, .unwind, .phi, .caught => return error.UnsupportedWasmControlFlow,
            .param, .nop, .umulh, .syscall, .memchr, .call_indirect, .fn_ptr, .global_addr, .extern_addr, .thread_addr, .argument_area, .stack_alloc, .str_ptr, .gep, .load8, .load16, .load32, .load64, .store8, .store16, .store32, .store64, .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64, .atomic_load, .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .atomic_cas, .atomic_fence => return error.UnsupportedWasmOperation,
        }
    }

    fn integer(b: Body, x: Inst) !void {
        var t = x.ty;
        if (x.op.isCompare()) {
            if (t != .i1) return error.WasmTypeMismatch;
            t = try b.typeOf(x.lhs);
            if (try b.typeOf(x.rhs) == .u64) t = .u64;
        }
        if (!t.isInt()) return error.WasmTypeMismatch;
        const wide = t == .u64;
        const w = b.w;
        if (x.op == .sdiv) {
            // Wasm traps on signed MIN / -1. SSA wraps, so negate for -1.
            try b.get(x.rhs, t);
            try w.byte(if (wide) 0x42 else 0x41);
            try w.sleb(-1);
            try w.byte(if (wide) 0x51 else 0x46);
            try w.byte(0x04); // if (result t)
            try w.byte(try wasm.valueType(t));
            try w.byte(if (wide) 0x42 else 0x41);
            try w.sleb(0);
            try b.get(x.lhs, t);
            try w.byte(if (wide) 0x7d else 0x6b);
            try w.byte(0x05);
        }
        try b.get(x.lhs, t);
        try b.get(x.rhs, t);
        if (x.op == .adds_c) {
            try w.byte(if (wide) 0x7c else 0x6a);
            try b.get(x.lhs, t);
        }
        const op: u8 = switch (x.op) {
            .add => 0x6a,
            .sub => 0x6b,
            .mul => 0x6c,
            .sdiv => 0x6d,
            .udiv => 0x6e,
            .urem => 0x70,
            .bit_and => 0x71,
            .bit_or => 0x72,
            .bit_xor => 0x73,
            .shl => 0x74,
            .asr => 0x75,
            .lsr => 0x76,
            .cmp_eq => 0x46,
            .cmp_ne => 0x47,
            .cmp_lt => 0x48,
            .cmp_ult, .adds_c, .subs_b => 0x49,
            .cmp_le => 0x4c,
            .cmp_ule => 0x4d,
            else => unreachable,
        };
        try w.byte(if (!wide) op else if (op < 0x60) op + 0x0b else op + 0x12);
        if (x.op == .sdiv) try w.byte(0x0b);
        if (wide and (x.op == .adds_c or x.op == .subs_b)) try w.byte(0xad);
    }

    fn floating(b: Body, x: Inst) !void {
        const t = try b.typeOf(x.lhs);
        if (!t.isFloat() or x.ty != (if (x.op.isCompare()) Type.i1 else t)) return error.WasmTypeMismatch;
        try b.get(x.lhs, t);
        if (x.op != .fneg and x.op != .fsqrt) try b.get(x.rhs, t);
        const op: u8 = switch (x.op) {
            .fadd => 0x92,
            .fsub => 0x93,
            .fmul => 0x94,
            .fdiv => 0x95,
            .fneg => 0x8c,
            .fsqrt => 0x91,
            .fcmp_eq => 0x5b,
            .fcmp_ne => 0x5c,
            .fcmp_lt => 0x5d,
            .fcmp_le => 0x5f,
            else => unreachable,
        };
        try b.w.byte(if (t == .f32) op else if (x.op.isCompare()) op + 6 else op + 14);
    }

    fn convert(b: Body, x: Inst) !void {
        const from = try b.typeOf(x.lhs);
        const to = x.ty;
        const w = b.w;
        try b.get(x.lhs, from);
        switch (x.op) {
            .reinterpret => try w.reinterpret(from, to),
            .float_resize => {
                if (!from.isFloat() or !to.isFloat() or to == from) return error.WasmTypeMismatch;
                try w.byte(if (to == .f32) 0xb6 else 0xbb);
            },
            .i64_to_f64, .u64_to_f64 => {
                if (from != .u64 or !to.isFloat()) return error.WasmTypeMismatch;
                const base: u8 = if (to == .f32) 0xb4 else 0xb9;
                try w.byte(base + @as(u8, @intFromBool(x.op == .u64_to_f64)));
            },
            .f64_to_u64, .f64_to_i64 => {
                if (!from.isFloat() or to != .u64) return error.WasmTypeMismatch;
                try w.byte(0xfc); // i64.trunc_sat
                const base: u8 = if (from == .f32) 4 else 6;
                try w.byte(base + @as(u8, @intFromBool(x.op == .f64_to_u64)));
            },
            else => unreachable,
        }
    }
};
