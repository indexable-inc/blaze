//! A private loop word can be passed by address after the loop. Until that
//! instruction only exact loads and stores may mention its stack address.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Escape = @This();

addr: u32,
block: u32,
before: u32,

pub fn find(f: *const ssa.Function, tracked: @import("../../l1_frontier.zig").DenseBitset) ?Escape {
    const blocks = f.blocks.items;
    if (blocks.len < 3) return null;
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    // Bound proof work even if every load belongs to a different allocation.
    var tried: [4]u32 = undefined;
    var count: usize = 0;
    for (ops, lhs) |op, addr| {
        if (op != .load64 or addr >= blocks[0].inst_end or ops[addr] != .stack_alloc or lhs[addr] != 8 or tracked.get(addr)) continue;
        if (std.mem.findScalar(u32, tried[0..count], addr) != null) continue;
        if (count == tried.len) break;
        tried[count] = addr;
        count += 1;
        if (prove(f, addr)) |found| return found;
    }
    return null;
}

fn prove(f: *const ssa.Function, addr: u32) ?Escape {
    for (f.phi_incomings.items) |arg| if (arg.value == addr) return null;
    var escape: ?Escape = null;
    var update = false;
    var backedge = false;
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const aux = f.insts.items(.aux);
    const ty = f.insts.items(.ty);
    for (f.blocks.items, 0..) |block, b| {
        var accessed = false;
        for (@import("cfg.zig").edges(f.insts.get(block.inst_end - 1))) |to| {
            if (to <= b) backedge = true;
        }
        for (block.inst_start + 1..block.inst_end) |i| {
            const op = ops[i];
            if (op.accessWidth() != 0 and lhs[i] == addr) {
                if (op == .load64 and rhs[i] == 0 and ty[i] == .u64) {
                    accessed = true;
                } else if (op == .store64 and aux[i] == 0 and rhs[i] != addr and ty[rhs[i]] == .u64) {
                    accessed = true;
                    if (b != 0) update = true;
                } else return null;
                continue;
            }
            const used = switch (op.operands()) {
                .none => false,
                .lhs => lhs[i] == addr,
                .pair => lhs[i] == addr or rhs[i] == addr,
                .triple => lhs[i] == addr or rhs[i] == addr or aux[i] == addr,
                .arguments, .indirect => (op == .call_indirect and aux[i] == addr) or
                    std.mem.findScalar(u32, f.callArgsOf(i), addr) != null,
            };
            if (!used) continue;
            // Rust casts formatting arguments to words. Publish before the
            // cast so every use of the derived address sees the final value.
            if (escape != null or b == 0 or (op != .store64 and op != .call and op != .reinterpret)) return null;
            escape = .{ .addr = addr, .block = @intCast(b), .before = @intCast(i) };
        }
        if (escape != null and escape.?.block == b and accessed) return null;
    }
    if (!update or !backedge) return null;
    const found = escape orelse return null;
    // Lowering may split formatting and output into consecutive call blocks.
    // A straight tail may neither re-enter the loop nor read a stale scalar.
    var at = found.block;
    for (0..f.blocks.items.len) |_| {
        const term = f.terminator(at);
        if (term.op == .ret) return found;
        if (term.op != .jump or term.aux >= f.blocks.items.len) return null;
        at = term.aux;
        const next = f.blocks.items[at];
        for (next.inst_start + 1..next.inst_end) |i| {
            if (ops[i].accessWidth() != 0 and lhs[i] == addr) return null;
        }
    }
    return null;
}
