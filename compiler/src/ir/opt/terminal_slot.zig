//! A private loop word can be passed by address after the loop. Until that
//! instruction only exact loads and stores may mention its stack address,
//! and no path from the escape point may reach another direct access.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const Escape = @This();

pub const max_escapes = 8;

addr: u32,
block: u32,
before: u32,
width: u8,

pub fn findAll(f: *const ssa.Function, tracked: @import("../../l1_frontier.zig").DenseBitset, scratch: std.mem.Allocator, out: *[max_escapes]Escape) !usize {
    const blocks = f.blocks.items;
    if (blocks.len < 2) return 0;
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    var tried: [16]u32 = undefined;
    var tried_count: usize = 0;
    var found: usize = 0;
    var visited: ?[]bool = null;
    var queue: ?[]u32 = null;
    defer if (visited) |v| scratch.free(v);
    defer if (queue) |q| scratch.free(q);

    for (ops, lhs) |op, addr| {
        const width = op.accessWidth();
        if (width == 0 or op.isStore()) continue;
        if (addr >= blocks[0].inst_end or ops[addr] != .stack_alloc or lhs[addr] != width or tracked.get(addr)) continue;
        if (std.mem.findScalar(u32, tried[0..tried_count], addr) != null) continue;
        if (tried_count == tried.len or found == max_escapes) break;
        tried[tried_count] = addr;
        tried_count += 1;
        if (visited == null) {
            visited = try scratch.alloc(bool, blocks.len);
            queue = try scratch.alloc(u32, blocks.len);
        }
        if (prove(f, addr, width, visited.?, queue.?)) |escape| {
            out[found] = escape;
            found += 1;
        }
    }
    return found;
}

fn prove(f: *const ssa.Function, addr: u32, width: u8, visited: []bool, queue: []u32) ?Escape {
    for (f.phi_incomings.items) |arg| if (arg.value == addr) return null;
    var escape: ?Escape = null;
    var update = false;
    var backedge = false;
    var expected_ty: ?ssa.IrType = null;
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const aux = f.insts.items(.aux);
    const ty = f.insts.items(.ty);
    const blocks = f.blocks.items;

    for (blocks, 0..) |block, b| {
        var escaped_here = false;
        for (cfg.edges(f.insts.get(block.inst_end - 1))) |to| {
            if (to != ssa.NONE and to <= b) backedge = true;
        }
        for (block.inst_start + 1..block.inst_end) |i| {
            const op = ops[i];
            const aw = op.accessWidth();
            if (aw != 0 and lhs[i] == addr) {
                if (escaped_here) return null;
                if (aw != width) return null;
                const off = if (op.isStore()) aux[i] else rhs[i];
                if (off != 0) return null;
                if (op.isStore()) {
                    if (rhs[i] == addr) return null;
                    const vty = ty[rhs[i]];
                    if (width < 8 and vty != .u64 and !(width == 4 and vty == .f32)) return null;
                    if (expected_ty) |et| {
                        if (et != vty) return null;
                    } else expected_ty = vty;
                    if (b != 0) update = true;
                } else {
                    const lty = ty[i];
                    if (width < 8 and lty != .u64) return null;
                    if (width == 8) {
                        if (expected_ty) |et| {
                            if (et != lty) return null;
                        } else expected_ty = lty;
                    }
                }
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
            // Publish before the first escaping use (e.g., taking &local for formatting or a call).
            if (escape != null or b == 0) return null;
            switch (op) {
                .store64, .call, .call_indirect, .reinterpret, .copy => {},
                else => return null,
            }
            escape = .{ .addr = addr, .block = @intCast(b), .before = @intCast(i), .width = width };
            escaped_here = true;
        }
    }
    if (!update or !backedge) return null;
    const found = escape orelse return null;

    // Prove no path from found.block can reach any direct load/store of addr
    // (including re-entering found.block itself or any loop block).
    @memset(visited, false);
    var head: usize = 0;
    var tail: usize = 0;
    for (cfg.edges(f.terminator(found.block))) |to| {
        if (to == ssa.NONE or to >= blocks.len or visited[to]) continue;
        visited[to] = true;
        queue[tail] = to;
        tail += 1;
    }
    while (head < tail) : (head += 1) {
        const b = queue[head];
        if (b == found.block) return null;
        const blk = blocks[b];
        for (blk.inst_start + 1..blk.inst_end) |i| {
            const op = ops[i];
            if (op.accessWidth() != 0 and lhs[i] == addr) return null;
            // Another escape cannot exist (checked above), so direct accesses are all that matter.
        }
        for (cfg.edges(f.terminator(b))) |to| {
            if (to == ssa.NONE or to >= blocks.len or visited[to]) continue;
            visited[to] = true;
            queue[tail] = to;
            tail += 1;
        }
    }
    return found;
}
