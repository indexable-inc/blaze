//! Forward edges branch to block labels. Back edges restart at a table entry.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const wasm = @import("wasm.zig");
const Writer = wasm.Writer;
const Type = ssa.IrType;
const Inst = ssa.Inst;
const V = ssa.ValueId;

pub fn write(a: std.mem.Allocator, w: *Writer, module: *const ssa.Module, f: *const ssa.Function, layout: wasm.Layout, calls: *wasm.Calls) !void {
    if (f.machine != null or f.convention != .system) return error.UnsupportedWasmFunction;
    const params = @as(u32, f.param_count) + @intFromBool(layout.stack());
    if (f.insts.len > std.math.maxInt(u32) - params) return error.WasmBodyTooLarge;
    try @import("../ir/opt/validate.zig").validateFunc(a, f, module);
    if (f.insts.items(.op)[1] == .phi) return error.InvalidWasmBlock;
    const blocks = f.blocks.items;
    const loop = for (blocks, 0..) |_, i| {
        for (@import("../ir/opt/cfg.zig").edges(f.terminator(@intCast(i)))) |dst| {
            if (dst <= i) break;
        } else continue;
        break true;
    } else false;
    const locals = try a.alloc(u32, f.insts.len);
    defer a.free(locals);
    @memset(locals, ssa.NONE);
    // Reserve the first i32 local for the dispatcher. Wasm initializes it to zero.
    var counts: [4]u32 = @splat(0);
    counts[0] = @intFromBool(loop);
    for (f.insts.items(.op), f.insts.items(.ty)) |op, t| {
        if (op != .param and op.producesValue() and t != .void) counts[try group(t)] += 1;
    }
    try w.uleb(@intCast(counts.len - std.mem.countScalar(u32, &counts, 0)));
    var next: u32 = params;
    for (&counts, 0..) |*count, i| {
        if (count.* == 0) continue;
        try w.uleb(count.*);
        try w.byte(0x7f - @as(u8, @intCast(i)));
        const start = next;
        next += count.*;
        count.* = start;
    }

    var body = Body{ .w = w, .f = f, .module = module, .locals = locals, .layout = layout, .dispatcher = params, .calls = calls };
    if (loop) counts[0] += 1;
    // Phi inputs can refer to later blocks. Number after dominance validation.
    for (f.insts.items(.op), f.insts.items(.ty), 0..) |op, t, i| {
        if (op == .stack_alloc and t != .ptr) return error.WasmTypeMismatch;
        if (op == .param) {
            const index = f.insts.items(.aux)[i];
            if (index >= f.param_count or t != f.param_types[index]) return error.InvalidWasmParameter;
            locals[i] = index;
        } else if (op.producesValue() and t != .void) {
            const local = &counts[try group(t)];
            locals[i] = local.*;
            local.* += 1;
            if (op == .stack_alloc) {
                const x = f.insts.get(i);
                if (x.aux != ssa.NONE) return error.UnsupportedWasmOperation;
                const start = std.mem.alignForward(u32, body.frame, x.rhs);
                const len = @max(x.lhs, 1);
                if (len > wasm.Layout.stack_limit - wasm.Layout.page - start) return error.WasmFrameTooLarge;
                body.frame = start + len;
                try body.frameAddress(start);
                try body.set(@intCast(i));
            }
        }
    }
    if (body.frame != 0) {
        body.frame = std.mem.alignForward(u32, body.frame, layout.stack_align);
        try body.frameAddress(body.frame);
        try w.byte(0x42);
        try w.sleb(wasm.Layout.stack_limit);
        try w.slice(&.{ 0x56, 0x04, 0x40, 0x00, 0x0b }); // trap before using an exhausted frame
    }

    // Label zero is innermost. Once its block closes, the next label is
    // depth zero. Forward jumps need no dispatcher even inside loops.
    if (loop) try w.slice(&.{ 0x03, 0x40 }); // loop
    for (1..blocks.len) |_| try w.slice(&.{ 0x02, 0x40 });
    if (loop) {
        try w.slice(&.{ 0x02, 0x40, 0x20 }); // block 0, local.get
        try w.uleb(params);
        try w.byte(0x0e); // br_table
        try w.uleb(@intCast(blocks.len));
        for (0..blocks.len) |i| try w.uleb(@intCast(i));
        try w.byte(0); // default
    }
    for (blocks, 0..) |block, index| {
        const id: u32 = @intCast(index);
        if (loop or id != 0) try w.byte(0x0b);
        for (block.inst_start + 1..block.inst_end - 1) |i| {
            const x = f.insts.get(i);
            if (x.op == .nop or x.op == .param or x.op == .phi or x.op == .stack_alloc) continue;
            try body.emit(x);
            if (x.ty != .void) try body.set(@intCast(i));
        }
        const end = f.terminator(id);
        switch (end.op.terminator() orelse return error.InvalidWasmBlock) {
            .jump => try body.edge(id, end.aux, 0),
            .branch => {
                try body.condition(end.lhs);
                try w.slice(&.{ 0x04, 0x40 }); // if
                try body.edge(id, end.rhs, 1);
                try w.byte(0x0b);
                try body.edge(id, end.aux, 0);
            },
            .ret => {
                // Wasm without its tail-call proposal has no jump to another function.
                if (end.rhs == ssa.TAIL) return error.UnsupportedWasmControlFlow;
                if (f.ret_type != .void) try body.get(end.lhs, f.ret_type);
                if (loop or id + 1 != blocks.len) try w.byte(0x0f);
            },
            .trap => try w.byte(0x00),
            .unwind => return error.UnsupportedWasmControlFlow,
        }
    }
    if (loop) try w.slice(&.{ 0x0b, 0x00 }); // end loop, unreachable
    try w.byte(0x0b);
}

fn group(t: Type) !u8 {
    return 0x7f - try wasm.valueType(t);
}

const Body = struct {
    w: *Writer,
    module: *const ssa.Module,
    calls: *wasm.Calls,
    f: *const ssa.Function,
    locals: []const u32,
    layout: wasm.Layout,
    dispatcher: u32,
    frame: u32 = 0,

    fn frameAddress(b: Body, offset: u32) !void {
        try b.w.byte(0x20);
        try b.w.uleb(b.f.param_count);
        if (offset != 0) {
            try b.w.byte(0x42);
            try b.w.sleb(offset);
            try b.w.byte(0x7c);
        }
    }

    fn set(b: Body, id: V) !void {
        if (b.locals[id] == ssa.NONE) return error.InvalidWasmOperand;
        try b.w.byte(0x21);
        try b.w.uleb(b.locals[id]);
    }

    fn edge(b: Body, from: u32, to: u32, nesting: u32) !void {
        const blocks = b.f.blocks.items;
        if (to >= blocks.len) return error.InvalidWasmBlock;
        // Stage the incoming values on the operand stack before writing
        // any local. This also handles simultaneous swaps on a back edge.
        const start = blocks[to].inst_start + 1;
        var i = start;
        while (b.f.insts.items(.op)[i] == .phi) : (i += 1) {
            for (b.f.phiArgsOf(i)) |arg| {
                if (arg.block != from) continue;
                try b.get(arg.value, b.f.insts.items(.ty)[i]);
                break;
            } else return error.InvalidWasmPhi;
        }
        while (i > start) {
            i -= 1;
            try b.set(i);
        }
        if (to == from + 1 and nesting == 0) return;
        const backward = to <= from;
        if (backward) {
            try b.w.byte(0x41); // i32.const
            try b.w.sleb(@as(i32, @bitCast(to)));
            try b.w.byte(0x21);
            try b.w.uleb(b.dispatcher);
        }
        const target: u32 = if (backward) @intCast(blocks.len) else to;
        try b.w.byte(0x0c); // br
        try b.w.uleb(target - from - 1 + nesting);
    }

    fn typeOf(b: Body, v: V) !Type {
        if (v >= b.locals.len or b.locals[v] == ssa.NONE) return error.InvalidWasmOperand;
        return b.f.insts.items(.ty)[v];
    }

    fn get(b: Body, v: V, t: Type) !void {
        const actual = try b.typeOf(v);
        try b.w.byte(0x20); // local.get
        try b.w.uleb(b.locals[v]);
        if (try wasm.valueType(actual) == try wasm.valueType(t)) return;
        if ((actual == .i1 or actual == .u32) and (t == .u64 or t == .ptr)) return b.w.byte(0xad); // i64.extend_i32_u
        return error.WasmTypeMismatch;
    }

    fn condition(b: Body, v: V) !void {
        const t = try b.typeOf(v);
        if (!t.isInt()) return error.WasmTypeMismatch;
        try b.get(v, t);
        if (t == .u64) try b.w.slice(&.{ 0x42, 0, 0x52 }); // i64.ne 0
    }

    // SSA addresses use 64-bit slots. Reject high bits before converting
    // to a Wasm32 index. Wasm checks the remaining bounds.
    fn index32(b: Body, v: V) !void {
        const w = b.w;
        const t = try b.typeOf(v);
        if (t == .u64 or t == .ptr) {
            try b.get(v, t);
            try w.byte(0x42);
            try w.sleb(std.math.maxInt(u32));
            try w.slice(&.{ 0x56, 0x04, 0x40, 0x00, 0x0b }); // if addr > max then trap
            try b.get(v, t);
            try w.byte(0xa7);
        } else try b.get(v, .u32);
    }

    fn memory(b: Body, x: Inst) !void {
        const w = b.w;
        try b.index32(x.lhs);
        const store = x.op.isStore();
        if (store) {
            if (x.ty != .void) return error.WasmTypeMismatch;
            try b.get(x.rhs, .u64);
        } else if (x.ty != .u64 and x.ty != .ptr) return error.WasmTypeMismatch;
        try w.byte(switch (x.op) {
            .load8 => 0x31,
            .load16 => 0x33,
            .load32 => 0x35,
            .load64 => 0x29,
            .store8 => 0x3c,
            .store16 => 0x3d,
            .store32 => 0x3e,
            .store64 => 0x37,
            else => unreachable,
        });
        try w.byte(@ctz(x.op.accessWidth()));
        try w.uleb(if (store) x.aux else x.rhs);
    }

    fn call(b: Body, x: Inst) !void {
        const all = b.f.call_args.items;
        if (x.rhs > ssa.MAX_PARAMS or x.lhs > all.len or x.rhs > all.len - x.lhs) return error.InvalidWasmCall;
        const args = all[x.lhs..][0..x.rhs];
        if (x.op == .call) {
            if (x.aux >= b.module.functions.items.len) return error.InvalidWasmCall;
            const target = &b.module.functions.items[x.aux];
            if (x.ty != target.ret_type or x.rhs != target.param_count) return error.InvalidWasmCall;
            for (args, 0..) |arg, i| try b.get(arg, target.param_types[i]);
            if (b.layout.stack()) try b.frameAddress(b.frame);
            try b.w.byte(0x10);
            return b.w.uleb(x.aux);
        }
        b.calls.indirect = true;
        var params: [ssa.MAX_PARAMS]Type = undefined;
        for (args, 0..) |arg, i| {
            params[i] = try b.typeOf(arg);
            try b.get(arg, params[i]);
        }
        const sig: wasm.Signature = .{ .params = params[0..args.len], .result = x.ty };
        if (b.layout.stack()) try b.frameAddress(b.frame);
        try b.index32(x.aux);
        try b.w.byte(0x11); // call_indirect checks null, bounds and the exact signature
        try b.w.uleb(try b.calls.typeId(sig, b.layout.stack()));
        try b.w.byte(0);
    }

    fn emit(b: Body, x: Inst) !void {
        const w = b.w;
        if (x.ty == .void and x.op != .call and x.op != .call_indirect and !x.op.isStore()) return error.UnsupportedWasmOperation;
        switch (x.op) {
            .str_ptr, .global_addr => {
                if (x.ty != .ptr and x.ty != .u64) return error.WasmTypeMismatch;
                const address = if (x.op == .str_ptr)
                    try wasm.Layout.address(b.layout.rodata, b.module.rodata.items, x.lhs, x.rhs)
                else
                    try wasm.Layout.address(b.layout.globals, b.module.globals.items, x.lhs, 0);
                try w.byte(0x42);
                try w.sleb(address);
            },
            .load8, .load16, .load32, .load64, .store8, .store16, .store32, .store64 => try b.memory(x),
            .gep => {
                if (x.ty != .ptr) return error.WasmTypeMismatch;
                try b.get(x.lhs, .u64);
                try b.get(x.rhs, .u64);
                if (x.aux != 1) {
                    try w.byte(0x42);
                    try w.sleb(x.aux);
                    try w.byte(0x7e); // i64.mul
                }
                try w.byte(0x7c); // i64.add
            },
            .const_u64 => {
                if (x.ty.isFloat()) {
                    var bytes: [8]u8 = undefined;
                    std.mem.writeInt(u64, &bytes, x.constVal(), .little);
                    try w.byte(if (x.ty == .f32) 0x43 else 0x44);
                    try w.slice(bytes[0..x.ty.byteWidth()]);
                } else if (x.ty == .u64 or x.ty == .ptr) {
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
                try b.condition(x.lhs);
                try w.byte(0x1b);
            },
            .call, .call_indirect => try b.call(x),
            .fn_ptr => {
                if (x.ty != .ptr) return error.WasmTypeMismatch;
                try w.byte(0x42);
                try w.sleb(try b.calls.slot(x.aux));
            },
            .add, .sub, .mul, .udiv, .sdiv, .urem, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .adds_c, .subs_b => try b.integer(x),
            .fadd, .fsub, .fmul, .fdiv, .fneg, .fsqrt, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => try b.floating(x),
            .reinterpret, .float_resize, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => try b.convert(x),
            .block, .jump, .branch, .ret, .trap, .unwind, .phi, .caught => return error.UnsupportedWasmControlFlow,
            .param, .nop, .umulh, .smulh, .syscall, .vector, .v128, .memchr, .extern_addr, .thread_addr, .argument_area, .stack_alloc, .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64, .atomic_load, .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .atomic_cas, .atomic_fence => return error.UnsupportedWasmOperation,
        }
    }

    fn integer(b: Body, x: Inst) !void {
        var t = x.ty;
        if (x.op.isCompare()) {
            if (t != .i1) return error.WasmTypeMismatch;
            t = try b.typeOf(x.lhs);
            const rhs = try b.typeOf(x.rhs);
            if (rhs == .u64 or rhs == .ptr) t = .u64;
        }
        if (!t.isInt() and t != .ptr) return error.WasmTypeMismatch;
        const wide = t == .u64 or t == .ptr;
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
