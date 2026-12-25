//! Braun SSA graph. Resolve reaching definitions, eliminate trivial phis,
//! then compact the sealed graph into block order.
const Allocator = @import("std").mem.Allocator;
const VarId = ssa.VarId;
const BlockId = ssa.BlockId;
const PhiIncoming = ssa.PhiIncoming;
const ssa = @import("mod.zig");
const ValueId = ssa.ValueId;
const Function = ssa.Function;
const SsaBuilder = ssa.SsaBuilder;
const NONE = ssa.NONE;

// During construction rhs indexes this table even after forwarding.
pub const PhiNode = struct {
    start: u32 = 0,
    count: u32 = 0,
    first_user: u32 = NONE,

    fn inputs(node: PhiNode, builder: *const SsaBuilder) []const PhiIncoming {
        return builder.inputs.items[node.start..][0..node.count];
    }
};
pub const PhiUse = struct { user: ValueId, next: u32 };

pub fn readVarRecursive(self: *SsaBuilder, var_id: VarId, blk: BlockId) Allocator.Error!ValueId {
    const block = &self.blocks.items[blk];
    if (block.sealed and block.preds.items.len == 1) {
        const v = try self.readVar(var_id, block.preds.items[0]);
        try self.hold(var_id, blk, v);
        return v;
    }
    const phi = try self.createPhiNode(blk, try self.typeOf(var_id));
    // Publish before recursive reads so loop backedges see the phi.
    try self.hold(var_id, blk, phi);
    if (!block.sealed) {
        try block.incomplete_phis.append(self.allocator, .{ .var_id = var_id, .phi = phi });
        return phi;
    }
    const value = try addPhiOperands(self, var_id, phi);
    if (value != phi) try self.hold(var_id, blk, value);
    return value;
}

fn holdsZero(ty: ssa.IrType) bool {
    return !ty.isVector() and !ty.isPair();
}

fn phiNode(self: *const SsaBuilder, phi: ValueId) *PhiNode {
    return &self.phi_nodes.items[self.insts.items(.rhs)[phi]];
}

pub fn addPhiOperands(self: *SsaBuilder, var_id: VarId, phi: ValueId) Allocator.Error!ValueId {
    // Recursive reads grow both flat pools but never change CFG edges.
    const preds = self.blocks.items[self.insts.items(.aux)[phi]].preds.items;
    const start = self.inputs.items.len;
    try self.inputs.resize(self.allocator, start + preds.len);
    for (preds, start..) |pred, i| {
        const v = try self.readVar(var_id, pred);
        self.inputs.items[i] = .{ .block = pred, .value = v };
    }
    try publish(self, phi, start, preds.len);
    return tryRemoveTrivialPhi(self, phi);
}

/// Gives a phi its inputs and tells the phis among them. All inputs are known by then, so recursive elimination
/// cannot collapse a partially filled phi.
pub fn publish(self: *SsaBuilder, phi: ValueId, start: usize, count: usize) Allocator.Error!void {
    const node = phiNode(self, phi);
    node.start = @intCast(start);
    node.count = @intCast(count);
    for (node.inputs(self)) |inc| {
        const v = self.resolve(inc.value);
        if (v == phi or self.insts.items(.op)[v] != .phi) continue;
        const source = phiNode(self, v);
        try self.uses.append(self.allocator, .{ .user = phi, .next = source.first_user });
        source.first_user = @intCast(self.uses.items.len - 1);
    }
}

/// Replaces a phi that no input has reached by `value`.
pub fn forward(self: *SsaBuilder, phi: ValueId, value: ValueId) Allocator.Error!void {
    try self.inputs.append(self.allocator, .{ .block = self.insts.items(.aux)[phi], .value = value });
    try publish(self, phi, self.inputs.items.len - 1, 1);
    _ = try tryRemoveTrivialPhi(self, phi);
}

pub fn tryRemoveTrivialPhi(self: *SsaBuilder, phi: ValueId) Allocator.Error!ValueId {
    if (self.insts.items(.op)[phi] != .phi) return self.resolve(phi);
    const node = phiNode(self, phi);
    var same: ValueId = NONE;
    for (node.inputs(self)) |inc| {
        const v = self.resolve(inc.value);
        if (v == same or v == phi) continue;
        if (same != NONE) return phi; // Non-trivial: at least two distinct operands
        same = v;
    }
    if (same == NONE) {
        return phi;
    }

    // Trivial phi: redirect all references from `phi` to `same`.
    const old_len = self.redirect.items.len;
    if (old_len < self.insts.len) {
        try self.redirect.resize(self.allocator, self.insts.len);
        @memset(self.redirect.items[old_len..], NONE);
    }
    self.redirect.items[phi] = same;
    self.insts.items(.op)[phi] = .copy;
    self.insts.items(.lhs)[phi] = same;

    // Recheck direct users and transfer surviving edges to the new root.
    var edge = node.first_user;
    while (edge != NONE) {
        const use = &self.uses.items[edge];
        const next = use.next;
        const user = use.user;
        _ = try tryRemoveTrivialPhi(self, user);
        const target = self.resolve(same);
        if (target != user and self.insts.items(.op)[user] == .phi and self.insts.items(.op)[target] == .phi) {
            const source = phiNode(self, target);
            use.next = source.first_user;
            source.first_user = edge;
        }
        edge = next;
    }
    return self.resolve(same);
}

/// Makes every redirect name its last value, so that following a chain costs one step for each use.
pub fn shorten(self: *SsaBuilder) void {
    const to = self.redirect.items;
    for (0..to.len) |i| {
        if (to[i] == NONE) continue;
        const last = self.resolve(@intCast(i));
        var x: ValueId = @intCast(i);
        while (x != last) {
            const next = to[x];
            to[x] = last;
            x = next;
        }
    }
}

inline fn mapVal(map: []const ValueId, v: ValueId) ValueId {
    return if (v == NONE) NONE else map[v];
}

inline fn mark(builder: *const SsaBuilder, used: []bool, value: ValueId) void {
    const id = builder.resolve(value);
    if (id < used.len) used[id] = true;
}

pub fn linearize(self: *const SsaBuilder, lines: ?*SsaBuilder.Lines) !Function {
    const old_len = self.insts.len;
    const remap = try self.allocator.alloc(ValueId, old_len);
    defer self.allocator.free(remap);
    @memset(remap, NONE);

    var out: Function = .{
        .name = self.name,
        .attrs = self.attrs,
        .param_types = self.param_types,
        .param_count = self.param_count,
        .ret_type = self.ret_type,
        .convention = self.convention,
    };
    errdefer out.deinit(self.allocator);

    const old_ops = self.insts.items(.op);
    const old_tys = self.insts.items(.ty);
    const old_lhss = self.insts.items(.lhs);
    const old_rhss = self.insts.items(.rhs);
    const old_auxs = self.insts.items(.aux);

    // For large functions (e.g. static table builders), coalesced constant stores and
    // folded shifts leave millions of unreferenced const_u64 slots. Strip dead const_u64s
    // here (after all lowering fixups have run) so out.insts and opt never allocate for them.
    const strip_dead_consts = old_len > 2048;
    var kept_est: usize = self.blocks.items.len + old_len;
    const used_const: ?[]bool = if (strip_dead_consts) blk: {
        const used = try self.allocator.alloc(bool, old_len);
        @memset(used, false);
        var dead_consts: usize = 0;
        for (self.blocks.items) |*b| {
            for (b.phis.items) |phi_id| {
                if (old_ops[phi_id] != .phi) continue;
                const node = phiNode(self, phi_id);
                for (node.inputs(self)) |inc| mark(self, used, inc.value);
            }
            for (b.body.items) |old_id| {
                const op = old_ops[old_id];
                if (op == .const_u64) dead_consts += 1;
                if (op == .copy and old_rhss[old_id] == NONE) continue;
                const layout = op.operands();
                switch (layout) {
                    .none => {},
                    .lhs => mark(self, used, old_lhss[old_id]),
                    .pair, .triple => {
                        mark(self, used, old_lhss[old_id]);
                        mark(self, used, old_rhss[old_id]);
                        if (layout == .triple) mark(self, used, old_auxs[old_id]);
                    },
                    .arguments, .indirect => {
                        if (layout == .indirect) mark(self, used, old_auxs[old_id]);
                        const start = old_lhss[old_id];
                        const argc = old_rhss[old_id];
                        for (self.call_args.items[start .. start + argc]) |a| mark(self, used, a);
                    },
                }
            }
        }
        var live_consts: usize = 0;
        for (old_ops, used) |op, u| {
            if (op == .const_u64 and u) live_consts += 1;
        }
        kept_est -= (dead_consts -| live_consts);
        break :blk used;
    } else null;
    defer if (used_const) |u| self.allocator.free(u);

    try out.insts.ensureTotalCapacity(self.allocator, kept_est);
    try out.blocks.ensureTotalCapacity(self.allocator, self.blocks.items.len);

    var pred_count: usize = 0;
    for (self.blocks.items) |*blk| pred_count += blk.preds.items.len;
    try out.block_preds.ensureTotalCapacity(self.allocator, pred_count);
    try out.call_args.ensureTotalCapacity(self.allocator, self.call_args.items.len);

    var incoming_count: usize = 0;

    // Pass 1: Lay out blocks contiguously and compute old -> new ValueId mapping.
    for (self.blocks.items, 0..) |*blk, b_idx| {
        const preds_start: u32 = @intCast(out.block_preds.items.len);
        out.block_preds.appendSliceAssumeCapacity(blk.preds.items);
        const inst_start: u32 = @intCast(out.insts.len);

        out.insts.appendAssumeCapacity(.{
            .op = .block,
            .ty = .void,
            .aux = @intCast(b_idx),
        });

        // No way comes in, so this is a variable that is read before it has a value. A phi would keep every pass from
        // the start of the function.
        const unset = blk.preds.items.len == 0;
        for (blk.phis.items) |phi_id| {
            if (old_ops[phi_id] != .phi or unset and holdsZero(old_tys[phi_id])) continue;
            const node = phiNode(self, phi_id);
            const new_id: ValueId = @intCast(out.insts.len);
            incoming_count += node.inputs(self).len;
            remap[phi_id] = new_id;
            out.insts.appendAssumeCapacity(.{
                .op = .phi,
                .ty = old_tys[phi_id],
                .lhs = 0,
                .rhs = 0,
                .aux = @intCast(b_idx),
            });
        }
        if (unset) {
            for (blk.phis.items) |phi_id| {
                if (old_ops[phi_id] != .phi or !holdsZero(old_tys[phi_id])) continue;
                remap[phi_id] = @intCast(out.insts.len);
                out.insts.appendAssumeCapacity(ssa.Inst.makeConst(old_tys[phi_id], 0));
            }
        }

        for (blk.body.items) |old_id| {
            const op = old_ops[old_id];
            // A copy that says something of its value stays.
            if (op == .nop or (op == .copy and old_rhss[old_id] == NONE)) continue;
            if (used_const) |used| if (op == .const_u64 and !used[old_id]) continue;
            const new_id: ValueId = @intCast(out.insts.len);
            remap[old_id] = new_id;
            out.insts.appendAssumeCapacity(.{
                .op = op,
                .ty = old_tys[old_id],
                .lhs = old_lhss[old_id],
                .rhs = old_rhss[old_id],
                .aux = old_auxs[old_id],
            });
        }

        const inst_end: u32 = @intCast(out.insts.len);
        out.blocks.appendAssumeCapacity(.{
            .inst_start = inst_start,
            .inst_end = inst_end,
            .preds_start = preds_start,
            .preds_len = @intCast(blk.preds.items.len),
        });
    }

    // Pass 2: Remap all operands & materialize phi_incomings / call_args cleanly.
    const ops = out.insts.items(.op);
    const lhss = out.insts.items(.lhs);
    const rhss = out.insts.items(.rhs);
    const auxs = out.insts.items(.aux);

    // A forwarded read must not overwrite the location of its definition.
    if (lines) |map| {
        try map.dense.resize(self.allocator, out.insts.len);
        @memset(map.dense.items, 0);
        for (map.original.items, 0..) |line, i| {
            if (remap[i] != NONE) map.dense.items[remap[i]] = line;
        }
    }
    // Resolve redirects once per forwarded definition, not per operand.
    for (self.redirect.items, 0..) |to, i| {
        if (to != NONE) remap[i] = remap[self.resolve(to)];
    }
    // First populate phi incomings from builder phi_nodes.
    try out.phi_incomings.ensureTotalCapacity(self.allocator, incoming_count);
    for (self.blocks.items) |*blk| {
        for (blk.phis.items) |old_phi_id| {
            if (old_ops[old_phi_id] != .phi) continue;
            const node = phiNode(self, old_phi_id);
            const new_phi_id = remap[old_phi_id];
            if (ops[new_phi_id] != .phi) continue;
            const start: u32 = @intCast(out.phi_incomings.items.len);
            for (node.inputs(self)) |inc| {
                out.phi_incomings.appendAssumeCapacity(.{
                    .block = inc.block,
                    .value = mapVal(remap, inc.value),
                });
            }
            lhss[new_phi_id] = start;
            rhss[new_phi_id] = @intCast(node.inputs(self).len);
        }
    }

    // Remap operands of every non-phi instruction.
    for (0..out.insts.len) |i| {
        const layout = ops[i].operands();
        switch (layout) {
            .none => {},
            .lhs => lhss[i] = mapVal(remap, lhss[i]),
            .pair, .triple => {
                lhss[i] = mapVal(remap, lhss[i]);
                rhss[i] = mapVal(remap, rhss[i]);
                if (layout == .triple) auxs[i] = mapVal(remap, auxs[i]);
            },
            .arguments, .indirect => {
                if (layout == .indirect) auxs[i] = mapVal(remap, auxs[i]);
                const old_start = lhss[i];
                const argc = rhss[i];
                const new_start: u32 = @intCast(out.call_args.items.len);
                for (self.call_args.items[old_start .. old_start + argc]) |a| {
                    out.call_args.appendAssumeCapacity(mapVal(remap, a));
                }
                lhss[i] = new_start;
            },
        }
    }

    return out;
}
