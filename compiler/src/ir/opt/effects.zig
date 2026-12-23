//! Immutable facts for one optimization batch. Incoming flags never prove effects.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Attrs = ssa.Attributes;

/// An explicit stack bounds depth even for long call chains. An edge to an
/// unfinished ancestor sees no guarantees, so cycles cannot prove themselves.
pub fn infer(a: std.mem.Allocator, module: *const ssa.Module) !ssa.CalleeFacts {
    const funcs = module.functions.items;
    const facts = try a.alloc(Attrs, funcs.len);
    errdefer a.free(facts);
    const seen = try a.alloc(bool, funcs.len);
    defer a.free(seen);
    @memset(seen, false);
    const Frame = struct { id: usize, next: usize = 0 };
    const stack = try a.alloc(Frame, funcs.len);
    defer a.free(stack);
    for (funcs, facts) |*f, *out| out.* = .{
        .cold = f.attrs.cold,
        .noreturn_ = f.attrs.noreturn_,
        .inlining = f.attrs.inlining,
    };
    for (funcs, 0..) |_, root| {
        if (seen[root]) continue;
        seen[root] = true;
        stack[0] = .{ .id = root };
        var depth: usize = 1;
        while (depth != 0) {
            const frame = &stack[depth - 1];
            const f = &funcs[frame.id];
            while (std.mem.findScalarPos(ssa.Op, f.insts.items(.op), frame.next, .call)) |i| {
                frame.next = i + 1;
                const id = f.insts.items(.aux)[i];
                if (id >= funcs.len or seen[id]) continue;
                seen[id] = true;
                stack[depth] = .{ .id = id };
                depth += 1;
                break;
            } else {
                facts[frame.id] = analyze(f, facts, facts[frame.id]);
                depth -= 1;
            }
        }
    }
    return facts;
}

fn analyze(f: *const ssa.Function, facts: ssa.CalleeFacts, unknown: Attrs) Attrs {
    if (f.machine != null or f.blocks.items.len == 0 or f.convention != .system or f.ret_type.isPair()) return unknown;
    var out = unknown;
    out.pure = true;
    out.readonly = true;
    out.nounwind = true;
    out.removable = !f.attrs.noreturn_;
    const ops = f.insts.items(.op);
    // Forward edges give a cheap termination proof. Even a side-effect-free
    // loop must run when its result is unused.
    for (f.blocks.items, 0..) |block, index| {
        if (block.inst_end <= block.inst_start or block.inst_end > ops.len) return unknown;
        const end = block.inst_end - 1;
        switch (ops[end].terminator() orelse return unknown) {
            .ret => {},
            .jump, .branch => {
                for (@import("cfg.zig").edges(f.insts.get(end))) |target| {
                    if (target != ssa.NONE and (target <= index or target >= f.blocks.items.len)) out.removable = false;
                }
            },
            .trap => {
                out.pure = false;
                out.nounwind = false;
                out.removable = false;
            },
            .unwind => return unknown,
        }
    }
    for (f.blocks.items) |block| {
        const is_trap_blk = ops[block.inst_end - 1] == .trap;
        for (block.inst_start..block.inst_end) |idx| {
            const op = ops[idx];
            const lhs = f.insts.items(.lhs)[idx];
            const target = f.insts.items(.aux)[idx];
            switch (op) {
                .block, .branch, .jump, .ret, .phi, .param, .nop, .copy, .const_u64, .reinterpret, .select, .gep => {},
                .str_ptr, .global_addr, .fn_ptr, .stack_alloc => {},
                .v128, .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr => {},
                .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => {},
                .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .fneg, .fsqrt => {},
                .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .float_resize => {},
                .trap => {
                    out.pure = false;
                    out.nounwind = false;
                    out.removable = false;
                },
                .call => {
                    if (is_trap_blk) {
                        out.pure = false;
                        out.nounwind = false;
                        out.removable = false;
                        continue;
                    }
                    if (target >= facts.len) return unknown;
                    const callee = facts[target];
                    if (callee.noreturn_) {
                        out.pure = false;
                        out.nounwind = false;
                        out.removable = false;
                    } else {
                        out.pure = out.pure and callee.pure;
                        out.readonly = out.readonly and callee.readonly;
                        out.nounwind = out.nounwind and callee.nounwind;
                        out.removable = out.removable and callee.removable;
                    }
                },
                .load8, .load16, .load32, .load64, .memchr => {
                    out.pure = false;
                    out.removable = false;
                },
                .store8, .store16, .store32, .store64 => {
                    out.pure = false;
                    out.removable = false;
                    var base = lhs;
                    var hops: u8 = 0;
                    while (hops < 4 and base < ops.len and (ops[base] == .gep or ops[base] == .copy)) : (hops += 1) {
                        base = f.insts.items(.lhs)[base];
                    }
                    if (base >= ops.len or ops[base] != .stack_alloc) out.readonly = false;
                },
                .vector => {
                    out.pure = false;
                    out.readonly = false;
                    out.removable = false;
                },
                // Division can trap even though it neither unwinds nor touches memory.
                .udiv, .sdiv, .urem => out.removable = false,
                .argument_area, .extern_addr, .thread_addr => return unknown,
                .caught, .unwind, .call_indirect, .syscall, .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => return unknown,
                .atomic_load, .atomic_store, .atomic_cas, .atomic_fence, .atomic_rmw_xchg => return unknown,
                .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor => return unknown,
            }
        }
    }
    return out;
}
