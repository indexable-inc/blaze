//! Match machine instructions without mutating emission state.
const ssa = @import("../../ir/ssa/mod.zig");
const Function = ssa.Function;
const Op = ssa.Op;
const ValueId = ssa.ValueId;
const regalloc = @import("regalloc.zig");

fn canDelay(func: *const Function, a: regalloc.Allocation, i: u32, u: u32) bool {
    const ops = func.insts.items(.op);
    const lhs = func.insts.items(.lhs);
    const rhs = func.insts.items(.rhs);
    const aux = func.insts.items(.aux);
    const op = ops[u];
    switch (ops[i]) {
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => if (lhs[u] != i or (op != .branch and op != .select)) return false,
        .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => if (lhs[u] != i or op != .branch) return false,
        .gep => {
            if (lhs[u] != i or a.locs[lhs[i]].tag == .stack_obj) return false;
            const size: u32 = switch (op) {
                .load8, .store8 => 1,
                .load16, .store16 => 2,
                .load32, .store32 => 4,
                .load64, .store64 => 8,
                else => return false,
            };
            const off = switch (op) {
                .load8, .load16, .load32, .load64 => rhs[u],
                else => aux[u],
            };
            if (off != 0 or (aux[i] != 1 and aux[i] != size)) return false;
        },
        .shl, .lsr => {
            switch (op) {
                .sub => if (rhs[u] != i) return false,
                .add, .bit_and, .bit_or, .bit_xor => {},
                else => return false,
            }
            // A carry chain can consume either of the next two high additions.
            if (op == .add or op == .sub) {
                const carry: Op = if (op == .add) .adds_c else .subs_b;
                if (ops[u - 1] == carry or ops[u - 2] == carry) return false;
            }
            if (ops[rhs[i]] != .const_u64) return false;
            const k = func.constValueAt(rhs[i]);
            if (k == 0 or k > 63) return false;
        },
        else => return false,
    }
    // Expired registers and spill slots survive gaps that emit no code.
    for ([_]u32{ lhs[i], rhs[i] }) |v| {
        const tag = a.locs[v].tag;
        if (tag == .remat or tag == .stack_obj or a.iv_end[v] >= u) continue;
        for (a.locs[i + 1 .. u]) |gap| if (gap.tag != .remat) return false;
    }
    return true;
}

const Extract = struct { hi: ValueId, lo: ValueId, amount: u6, last: ValueId };

fn extract(func: *const Function, a: regalloc.Allocation, i: u32, end: u32) ?Extract {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const op = ops[i];
    const locs = a.locs;
    if ((op != .shl and op != .lsr) or a.use_count[i] != 1) return null;
    // Rematerialized constants emit no code and cannot overwrite either input.
    var second = i + 1;
    while (second < end and locs[second].tag == .remat) second += 1;
    if (second >= end or a.use_count[second] != 1) return null;
    const left = if (op == .shl) i else second;
    const right = if (op == .lsr) i else second;
    if (ops[left] != .shl or ops[right] != .lsr) return null;
    var join = second + 1;
    while (join < end and locs[join].tag == .remat) join += 1;
    if (join >= end or ops[join] != .bit_or) return null;
    if (!((lhss[join] == left and rhss[join] == right) or
        (lhss[join] == right and rhss[join] == left))) return null;
    if (ops[rhss[left]] != .const_u64 or ops[rhss[right]] != .const_u64) return null;
    const k = func.constValueAt(rhss[right]);
    if (k == 0 or k >= 64 or func.constValueAt(rhss[left]) != 64 - k) return null;
    return .{ .hi = lhss[left], .lo = lhss[right], .amount = @intCast(k), .last = join };
}

const Chain = struct { x: ?ValueId, y: ?ValueId, last: ValueId };

fn chain(func: *const Function, use_count: []const u32, i: u32, end: u32) ?Chain {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const op = ops[i];
    if ((op != .add and op != .sub) or end - i < 2) return null;
    const sub = op == .sub;
    const carry = i + 1;
    const flag_op: Op = if (sub) .subs_b else .adds_c;
    if (ops[carry] == flag_op and lhss[carry] == lhss[i] and rhss[carry] == rhss[i]) {
        var last = carry;
        var x: ?ValueId = null;
        var y: ?ValueId = null;
        const next = carry + 1;
        if (use_count[carry] == 1 and next < end and ops[next] == op) {
            if (rhss[next] == carry or (!sub and lhss[next] == carry)) {
                x = if (rhss[next] == carry) lhss[next] else rhss[next];
                last = next;
            } else if (use_count[next] == 1 and next + 1 < end and ops[next + 1] == op and
                ((lhss[next + 1] == next and rhss[next + 1] == carry) or
                    (!sub and lhss[next + 1] == carry and rhss[next + 1] == next)))
            {
                x = lhss[next];
                y = rhss[next];
                last = next + 1;
            }
        }

        return .{ .x = x, .y = y, .last = last };
    }
    return null;
}

const mir = @import("../mfunc.zig");
const reg = mir.VReg.of;

fn alu(op: Op) ?mir.Op {
    return switch (op) {
        .add => .add,
        .sub => .sub,
        .bit_and => .and_,
        .bit_or => .orr,
        .bit_xor => .eor,
        else => null,
    };
}

// Only pure producers move. Never cross a block edge or extend an
// allocated interval through a possible overwrite.
fn schedule(m: *mir.MFunc, f: *const Function, a: regalloc.Allocation, i: u32, end: u32) bool {
    if (a.use_count[i] != 1) return false;
    const u = a.single_user[i];
    if (u <= i or u >= end or m.op(u) != .expand or !canDelay(f, a, i, u)) return false;
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    var inst: mir.Inst = switch (ops[i]) {
        .gep => .{
            .op = if (ops[u].isStore()) .str_index else .ldr_index,
            .lhs = reg(lhs[i]),
            .rhs = reg(rhs[i]),
            .shift = .{ .amount = @intCast(@ctz(f.insts.items(.aux)[i])) },
        },
        .shl, .lsr => .{
            .op = alu(ops[u]).?,
            .lhs = reg(if (rhs[u] == i) lhs[u] else rhs[u]),
            .rhs = reg(lhs[i]),
            .shift = .{ .amount = @intCast(f.constValueAt(rhs[i])), .right = ops[i] == .lsr },
        },
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => .{
            .op = if (ops[u] == .branch) .cmp_branch else .cmp_select,
            .lhs = reg(i),
        },
        else => unreachable,
    };
    if (inst.op == .and_ and inst.shift.right and ops[inst.lhs.id()] == .const_u64) {
        const mask = f.constValueAt(inst.lhs.id());
        const width = @ctz(~mask);
        if (width < 64 and mask & (mask +% 1) == 0) {
            if (@import("enc.zig").BitRange.init(inst.shift.amount, width)) |range| {
                inst.op = .ubfx;
                inst.field_end = range.last;
                inst.lhs = .zero;
            }
        }
    }
    m.set(i, .{ .op = .folded });
    m.set(u, inst);
    return true;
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

fn vector(f: *const Function, i: u32, op: ssa.VectorOp, slots: []const u5) mir.Vector {
    var v = mir.Vector{ .op = op };
    if (slots.len == 0 or op == .cas128) return v;
    const args = f.callArgsOf(i);
    if (args.len != op.arity()) return v; // The emitter rejects the malformed call.
    v.lhs = slots[args[0]];
    if (op.binary()) v.rhs = slots[args[1]];
    if (op.vectorResult()) v.dst = slots[args[args.len - 1]];
    return v;
}

pub fn block(m: *mir.MFunc, f: *const Function, a: regalloc.Allocation, scalars: []const @import("emit.zig").Scalar, vectors: []const u5, first: u32, end: u32) void {
    m.begin(first, end);
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    var i = first;
    while (i < end) : (i += 1) {
        if (m.op(i) != .expand or (scalars.len != 0 and scalars[i] != .ordinary)) continue;
        if (ops[i] == .syscall) {
            if (ssa.VectorOp.decode(f.insts.items(.aux)[i])) |op|
                m.set(i, .{ .op = .neon, .vector = vector(f, i, op, vectors) });
            continue;
        }
        if (float(f, i)) |value| {
            var first_op = value;
            // A pair is one allocation proof group. Nothing in between
            // can touch v0 and the two arithmetic instructions round separately.
            if (i + 1 < end and a.use_count[i] == 1 and a.single_user[i] == i + 1) {
                if (float(f, i + 1)) |next| {
                    if (next.fp.bank == value.fp.bank and ((next.lhs == reg(i)) != (next.rhs == reg(i)))) {
                        first_op.fp.forward = true;
                        m.set(i + 1, next);
                    }
                }
            }
            m.set(i, first_op);
            if (first_op.fp.forward) i += 1;
            continue;
        }
        if (extract(f, a, i, end)) |x| {
            m.set(i, .{ .op = .extr, .lhs = reg(x.hi), .rhs = reg(x.lo), .result = reg(x.last), .shift = .{ .amount = x.amount } });
            i = x.last;
            continue;
        }
        if (schedule(m, f, a, i, end)) continue;
        if (chain(f, a.use_count, i, end)) |c| {
            m.set(i, .{
                .op = if (ops[i] == .sub) .subs_sbc else .adds_adc,
                .lhs = reg(c.x orelse ssa.NONE),
                .rhs = reg(c.y orelse ssa.NONE),
                .result = reg(c.last),
            });
            i = c.last;
            continue;
        }
        const op = alu(ops[i]) orelse continue;
        if (a.locs[lhs[i]].tag == .reg and a.locs[rhs[i]].tag == .reg)
            m.set(i, .{ .op = op, .lhs = reg(lhs[i]), .rhs = reg(rhs[i]) });
    }
}
