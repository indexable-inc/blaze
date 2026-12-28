//! Match machine instructions without mutating emission state.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const Function = ssa.Function;
const Op = ssa.Op;
const ValueId = ssa.ValueId;
const regalloc = @import("regalloc.zig");
const joined = @import("joined.zig");
const opt = @import("../../ir/opt.zig");
const vector_homes = @import("../vector_homes.zig");
const arithmetic = @import("arithmetic.zig");
const assert = std.debug.assert;
const mem = std.mem;

/// Two loads separated by the arithmetic on the first often get the same
/// register. Put them together before allocation so the existing pair rule
/// can see two distinct destinations. Preserve the order of memory and faults.
pub fn gatherLoads(a: mem.Allocator, original: *const Function, lowered: *?Function) !void {
    if (!opt.passes.runs(.paired_loads)) return;
    const f = if (lowered.*) |*x| x else original;
    var plan: opt.Rewrite = .{ .a = a, .base = f.insts.len };
    defer plan.deinit();
    const ops = f.insts.items(.op);
    var i: u32 = 0;
    while (i < ops.len) : (i += 1) {
        if (ops[i] != .load64 and ops[i] != .load32) continue;
        const first = f.insts.get(i);
        var j = i + 1;
        // Limit the extra live range to a short chain of word arithmetic.
        while (j < ops.len and j - i <= 12) : (j += 1) {
            switch (ops[j]) {
                .add,
                .sub,
                .mul,
                .umulh,
                .smulh,
                .bit_xor,
                .bit_and,
                .bit_or,
                .shl,
                .lsr,
                .asr,
                .ror,
                .ror32,
                .const_u64,
                => continue,
                else => break,
            }
        }
        if (j >= ops.len or j - i > 12 or ops[j] != first.op) continue;
        const second = f.insts.get(j);
        if (first.lhs != second.lhs) continue;
        const width = first.op.accessWidth();
        const low = @min(first.rhs, second.rhs);
        if (@max(first.rhs, second.rhs) - low != width or low % width != 0 or low / width > 63) continue;
        if (j != i + 1) {
            const loaded = try plan.emit(second);
            try plan.stage(i + 1, .insert);
            try plan.replace(j, loaded);
        }
        i = j;
    }
    if (plan.edits.items.len == 0) return;
    if (lowered.* == null) lowered.* = try original.clone(a);
    _ = plan.commit(a, &lowered.*.?) catch |err| switch (err) {
        error.OutOfMemory => |full| return full,
        // Every replacement names a fresh instruction using the earlier base.
        error.InvalidRewrite => unreachable,
    };
}

/// Remove one uniform operand of a commutative operation.
fn splitSplat(f: *const Function, x: ssa.Inst, word: u64) ?struct { value: ValueId, splat: ValueId } {
    assert(x.op == .v128);
    for ([2]ValueId{ x.lhs, x.rhs }, [2]ValueId{ x.rhs, x.lhs }) |id, other| {
        const v = f.insts.get(id);
        if (v.op == .v128 and v.aux == ssa.VectorOp.vsplat64.encode() and constant(f, v.lhs) == word)
            return .{ .value = other, .splat = id };
    }
    return null;
}

/// CMTST sets every bit of a lane iff its two operands share a set bit.
/// Match before assigning vector homes so allocation sees the actual live ranges.
pub fn testBits(a: mem.Allocator, original: *const Function, lowered: *?Function) !void {
    if (!opt.passes.runs(.masks)) return;
    const f = if (lowered.*) |*x| x else original;
    var uses: []u32 = &.{};
    defer if (uses.len != 0) a.free(uses);
    var at: usize = 0;
    while (mem.findScalarPos(u32, f.insts.items(.aux), at, ssa.VectorOp.vxor128.encode())) |i| {
        at = i + 1;
        const invert = f.insts.get(i);
        if (invert.op != .v128) continue;
        const outer = splitSplat(f, invert, std.math.maxInt(u64)) orelse continue;
        const eq = f.insts.get(outer.value);
        if (eq.op != .v128) continue;
        const word: u32 = switch (eq.aux) {
            ssa.VectorOp.veq_u8x16.encode() => 0x4e208c00,
            ssa.VectorOp.veq_u16x8.encode() => 0x4e608c00,
            ssa.VectorOp.veq_u32x4.encode() => 0x4ea08c00,
            else => continue,
        };
        const inner = splitSplat(f, eq, 0) orelse continue;
        const both = f.insts.get(inner.value);
        if (both.op != .v128 or both.aux != ssa.VectorOp.vand128.encode()) continue;
        if (uses.len == 0) uses = try vector_homes.useCounts(a, f);
        if (uses[outer.value] != 1 or uses[inner.value] != 1) continue;
        if (lowered.* == null) lowered.* = try original.clone(a);
        const out = &lowered.*.?;
        const code: ssa.Encoded = @bitCast(word);
        assert(code.takes(2));
        const start: u32 = @intCast(out.call_args.items.len);
        try out.call_args.appendSlice(a, &.{ both.lhs, both.rhs });
        out.insts.set(i, .{ .op = .encoded, .ty = invert.ty, .lhs = start, .rhs = 2, .aux = code.encode() });
        // Each edge disappears once. Constants can still feed unrelated comparisons.
        for ([4]ValueId{ outer.value, inner.value, outer.splat, inner.splat }) |v| {
            assert(uses[v] > 0);
            uses[v] -= 1;
            if (uses[v] == 0) out.insts.set(v, .{ .op = .nop, .ty = .void });
        }
    }
}

/// BCAX computes a ^ (b & ~c). Invert a uniform mask once at its definition.
/// Keep the original for unrelated uses only when two folds pay for the extra MOVI.
pub fn maskedXor(a: mem.Allocator, original: *const Function, lowered: *?Function) !void {
    if (!opt.passes.runs(.masks)) return;
    const f = if (lowered.*) |*x| x else original;
    const Match = struct { at: ValueId, base: ValueId, bits: ValueId, mask: ValueId };
    var sites: std.ArrayList(Match) = .empty;
    defer sites.deinit(a);
    var uses: []u32 = &.{};
    defer if (uses.len != 0) a.free(uses);
    var masks: []u32 = &.{};
    defer if (masks.len != 0) a.free(masks);
    var at: usize = 1;
    while (mem.findScalarPos(u32, f.insts.items(.aux), at, ssa.VectorOp.vxor128.encode())) |i| {
        at = i + 1;
        const x = f.insts.get(i);
        if (x.op != .v128) continue;
        // Adjacent operations never extend a live range across a call.
        const both = f.insts.get(i - 1);
        if (both.op != .v128 or both.aux != ssa.VectorOp.vand128.encode()) continue;
        const base = if (x.lhs == i - 1) x.rhs else if (x.rhs == i - 1) x.lhs else continue;
        for ([2]ValueId{ both.lhs, both.rhs }, [2]ValueId{ both.rhs, both.lhs }) |id, bits| {
            const mask = f.insts.get(id);
            if (mask.op != .v128 or mask.aux != ssa.VectorOp.vsplat64.encode()) continue;
            const word = constant(f, mask.lhs) orelse continue;
            if (@import("enc.zig").moviSplat(0, ~word, 8) == null) continue;
            if (uses.len == 0) {
                uses = try vector_homes.useCounts(a, f);
                masks = try a.alloc(u32, f.insts.len);
                @memset(masks, 0);
            }
            if (uses[i - 1] != 1) continue;
            masks[id] += 1;
            try sites.append(a, .{ .at = @intCast(i), .base = base, .bits = bits, .mask = id });
            break;
        }
    }
    var plan: opt.Rewrite = .{ .a = a, .base = f.insts.len };
    defer plan.deinit();
    // Replace counts with the virtual IDs of the inverses. Never rewrite a
    // scalar mask, which may still feed word operations elsewhere.
    for (masks, 0..) |*n, id| {
        if (n.* == 0) continue;
        assert(n.* <= uses[id]);
        const private = n.* == uses[id];
        if (!private and n.* == 1) {
            n.* = 0;
            continue;
        }
        var inverse = f.insts.get(id);
        inverse.lhs = try plan.emit(ssa.Inst.makeConst(.u64, ~f.constValueAt(inverse.lhs)));
        inverse.rhs = inverse.lhs;
        n.* = try plan.emit(inverse);
        try plan.stage(@intCast(id), if (private) .replace else .insert);
    }
    if (plan.edits.items.len == 0) return;
    if (lowered.* == null) lowered.* = try original.clone(a);
    const out = &lowered.*.?;
    for (sites.items) |site| {
        if (masks[site.mask] == 0) continue;
        const code: ssa.Encoded = @bitCast(@as(u32, 0xce200000));
        assert(code.takes(3));
        const start: u32 = @intCast(out.call_args.items.len);
        try out.call_args.appendSlice(a, &.{ site.base, site.bits, masks[site.mask] });
        out.insts.set(site.at, .{
            .op = .encoded,
            .ty = out.insts.items(.ty)[site.at],
            .lhs = start,
            .rhs = 3,
            .aux = code.encode(),
        });
        out.insts.set(site.at - 1, .{ .op = .nop, .ty = .void });
    }
    _ = plan.commit(a, out) catch |err| switch (err) {
        error.OutOfMemory => |full| return full,
        // Each splat is edited once. Its replacement has a fresh ID.
        error.InvalidRewrite => unreachable,
    };
}

fn canDelay(m: *const mir.MFunc, func: *const Function, a: regalloc.Allocation, i: u32, u: u32) bool {
    const ops = func.insts.items(.op);
    const lhs = func.insts.items(.lhs);
    const rhs = func.insts.items(.rhs);
    const aux = func.insts.items(.aux);
    const op = ops[u];
    switch (ops[i]) {
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => if (lhs[u] != i or (op != .branch and op != .select))
            return false,
        .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => if (lhs[u] != i or op != .branch) return false,
        .gep => {
            const size = addresses(func, i, u, a.locs[lhs[i]]) orelse return false;
            if (aux[i] != 1 and aux[i] != size) return false;
        },
        .add => {
            _ = addresses(func, i, u, a.locs[lhs[i]]) orelse return false;
            if (ops[i + 1] == .adds_c) return false;
            // A sum with a constant is one instruction, and the constant would take one too.
            if (a.locs[lhs[i]].tag != .stack_obj and a.locs[lhs[i]].tag != .reg and a.locs[lhs[i]].tag != .spill) {
                return false;
            }
            if (a.locs[rhs[i]].tag != .reg and a.locs[rhs[i]].tag != .spill) return false;
        },
        .bit_xor => {
            if (constant(func, rhs[i]) != std.math.maxInt(u64)) return false;
            if (op != .bit_and and op != .bit_or and op != .bit_xor) return false;
            // A constant on the other side is a part of the instruction, and would need a register then.
            if (constant(func, if (rhs[u] == i) lhs[u] else rhs[u]) != null) return false;
        },
        .sub => {
            if (constant(func, lhs[i]) != 0) return false;
            if (op != .add and (op != .gep or aux[u] != 1 or rhs[u] != i)) return false;
            if (op == .add and (ops[u - 1] == .adds_c or ops[u - 2] == .adds_c)) return false;
        },
        .bit_and => {
            // The shift is a part of the sum that it goes into, if there is one.
            if (op != .shl or rhs[u] == i or (a.use_count[u] == 1 and alu(ops[a.single_user[u]]) != null)) return false;
            const mask = constant(func, rhs[i]) orelse return false;
            if (mask == 0 or mask & (mask +% 1) != 0 or turn(func, u) == null) return false;
        },
        .shl, .lsr, .ror => {
            switch (op) {
                .asr => if (ops[i] != .shl or lhs[u] != i or turn(func, u) == null) return false,
                .sub => if (rhs[u] != i or ops[i] == .ror) return false,
                .add => if (ops[i] == .ror) return false,
                .bit_and, .bit_or, .bit_xor => {},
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
    return survive(m, func, a, .{ lhs[i], rhs[i] }, i, u, &.{});
}

fn constant(f: *const Function, v: u32) ?u64 {
    return if (f.insts.items(.op)[v] == .const_u64) f.constValueAt(v) else null;
}

/// A logical instruction can take a shifted register or an immediate.
/// When selection can use the shift, budget a register for the other input.
pub fn logicalShift(f: *const Function, v: u32) bool {
    return switch (f.insts.items(.op)[v]) {
        .shl, .lsr, .ror => turn(f, v) != null,
        else => false,
    };
}

/// By how many bits the shift `v` of a whole word moves it, if that is known and not nothing.
fn turn(f: *const Function, v: u32) ?u6 {
    const x = f.insts.get(v);
    const k = constant(f, x.rhs) orelse return null;
    return if (x.ty == .u64 and k != 0 and k < 64) @intCast(k) else null;
}

/// Whether row `i` is an instruction that made one of its operands part of itself.
fn whole(m: *const mir.MFunc, i: u32) bool {
    return switch (m.op(i)) {
        .add, .sub, .and_, .orr, .eor => m.rows.items(.shift)[i].amount != 0,
        .ubfx, .sbfx, .bic, .orn, .eon, .minus => true,
        else => false,
    };
}

/// How many bytes `u` reads or writes at the address `i`, and nowhere beside it.
fn addresses(f: *const Function, i: u32, u: u32, base: @import("types.zig").Loc) ?u32 {
    const x = f.insts.get(u);
    const size: u32 = switch (x.op) {
        .load8, .store8 => 1,
        .load16, .store16 => 2,
        .load32, .store32 => 4,
        .load64, .store64 => 8,
        else => return null,
    };
    const off = if (x.op.isLoad()) x.rhs else x.aux;
    // An indexed access has no immediate. For a local, include the field
    // offset in the instruction that forms the base from the stack pointer.
    if (off != 0 and (base.tag != .stack_obj or off > 4095 -| base.val)) return null;
    return if (x.lhs == i and f.insts.items(.ty)[i].byteWidth() == 8) size else null;
}

/// Whether both values are still where they were at `i` when `u` runs. Expired registers and spill slots survive gaps
/// that do not clobber their home. A row that emits nothing where it stands does not, and neither do those of `with`.
fn survive(
    m: *const mir.MFunc,
    func: *const Function,
    a: regalloc.Allocation,
    values: [2]u32,
    i: u32,
    u: u32,
    with: []const u32,
) bool {
    const ops = func.insts.items(.op);
    for (values) |v| {
        const loc = a.locs[v];
        if (loc.tag == .remat or loc.tag == .stack_obj or a.holds(v, u)) continue;
        if (loc.tag != .reg and loc.tag != .spill) return false;
        if (loc.tag == .reg and loc.val >= 31) return false;
        for (i + 1..u) |g| {
            for (a.savesAt(@intCast(g))) |save| {
                if (save.store and save.place.tag == loc.tag and save.place.val == loc.val) return false;
                if (save.load and loc.tag == .reg and loc.val == save.register) return false;
            }
            const gap = a.locs[g];
            if (gap.tag == loc.tag and
                gap.val == loc.val and
                m.op(@intCast(g)) != .folded and
                mem.findScalar(u32, with, @intCast(g)) == null)
            {
                return false;
            }
            if (loc.tag == .reg) switch (ops[g]) {
                .call,
                .call_indirect,
                .syscall,
                .memchr,
                .thread_addr,
                .vector,
                .v128,
                .encoded,
                .caught,
                .atomic_rmw_add,
                .atomic_rmw_sub,
                .atomic_rmw_xchg,
                .atomic_rmw_and,
                .atomic_rmw_or,
                .atomic_rmw_xor,
                .atomic_cas,
                => return false,
                else => {},
            };
        }
        for (a.savesAt(u)) |save| {
            if (save.store and save.place.tag == loc.tag and save.place.val == loc.val) return false;
        }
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
    // One word on both sides is a rotation, which `rotations` makes before this. Here the register check could not tell
    // the shift from the whole: both depend on that word alone.
    if (lhss[left] == lhss[right]) return null;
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

// Unsigned addition wraps exactly when its result is less than either
// input. Require the actual full word sum, never a truncated value.
fn wraps(f: *const Function, sum: u32) bool {
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    return f.insts.items(.ty)[sum] == .u64 and f.insts.items(.op)[sum + 1] == .cmp_ult and
        lhs[sum + 1] == sum and (rhs[sum + 1] == lhs[sum] or rhs[sum + 1] == rhs[sum]);
}

// p = x+y, a = p<x, s = p+carry, b = s<p, out = a|b.
// If x+y overflowed, p cannot be MAX, so the two carries are
// mutually exclusive. ADCS produces exactly s and out. Only s and
// out may escape. No loads or stores move across the group.
pub const limb_rows = 5;
const middle_rows = 3 * limb_rows;
/// A sum, its carry, the middle limbs, and the two rows of a high sum.
const longest_chain = 2 + middle_rows + 2;

fn limb(f: *const Function, uses: []const u32, p: u32) bool {
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const sum = p + 2;
    const out = p + 4;
    return ops[p] == .add and wraps(f, p) and uses[p] == 3 and uses[p + 1] == 1 and
        ops[sum] == .add and ((lhs[sum] == p and rhs[sum] == p - 1) or (rhs[sum] == p and lhs[sum] == p - 1)) and
        wraps(f, sum) and rhs[sum + 1] == p and uses[sum + 1] == 1 and ops[out] == .bit_or and
        ((lhs[out] == p + 1 and rhs[out] == sum + 1) or (rhs[out] == p + 1 and lhs[out] == sum + 1));
}

fn chain(func: *const Function, use_count: []const u32, i: u32, end: u32) ?Chain {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const op = ops[i];
    if ((op != .add and op != .sub) or end - i < 2) return null;
    const sub = op == .sub;
    const carry = i + 1;
    if (!sub and wraps(func, i)) {
        var p = carry + 1;
        // The allocation checker records eight ordered operand pairs per
        // group. One low comparison and two per middle limb fit three.
        while (p - (carry + 1) < middle_rows and
            end - p >= limb_rows and
            use_count[p - 1] == 1 and
            limb(func, use_count, p))
        {
            p += limb_rows;
        }
        return high(func, use_count, p - 1, end, false);
    }
    const flag_op: Op = if (sub) .subs_b else .adds_c;
    if (ops[carry] == flag_op and lhss[carry] == lhss[i] and rhss[carry] == rhss[i]) {
        return high(func, use_count, carry, end, sub);
    }
    return null;
}

/// Whether the comparison `i` has one user, and that takes it from the flags.
fn asked(func: *const Function, use_count: []const u32, i: u32, end: u32) bool {
    if (use_count[i] != 1) return false;
    for (i + 1..end) |u| {
        if (func.insts.items(.lhs)[u] == i) switch (func.insts.items(.op)[u]) {
            .branch, .select => return true,
            else => {},
        };
    }
    return false;
}

fn high(func: *const Function, use_count: []const u32, carry: u32, end: u32, sub: bool) Chain {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const op: Op = if (sub) .sub else .add;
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

const mir = @import("../mfunc.zig");
const reg = mir.VReg.of;

/// `base + (index << k)` that took its shift in already is the address of one access of `1 << k` bytes.
fn scaled(m: *mir.MFunc, f: *const Function, a: regalloc.Allocation, i: u32, end: u32) bool {
    if (m.op(i) != .add or a.use_count[i] != 1) return false;
    const u = a.single_user[i];
    if (u <= i or u >= end) return false;
    const size = addresses(f, i, u, .{}) orelse return false;
    var inst = m.get(i);
    if (inst.shift.how != .lsl or @as(u64, 1) << inst.shift.amount != size) return false;
    if (a.locs[inst.lhs.id()].tag != .reg and a.locs[inst.lhs.id()].tag != .spill) return false;
    if (!survive(m, f, a, .{ inst.lhs.id(), inst.rhs.id() }, i, u, &.{})) return false;
    inst.op = if (f.insts.items(.op)[u].isStore()) .str_index else .ldr_index;
    m.set(i, .{ .op = .folded });
    m.set(u, inst);
    return true;
}

const alu = @import("../selection.zig").alu;
pub const float = @import("../selection.zig").float;

// Only pure producers move. Never cross a block edge or extend an
// allocated interval through a possible overwrite.
fn schedule(m: *mir.MFunc, f: *const Function, a: regalloc.Allocation, i: u32, end: u32) bool {
    if (a.use_count[i] != 1) return false;
    const u = a.single_user[i];
    if (u <= i or u >= end or !canDelay(m, f, a, i, u)) return false;
    // Two shifts can feed one ALU instruction. Claim its shifted operand once.
    if (whole(m, u)) return false;
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    var inst: mir.Inst = switch (ops[i]) {
        .gep, .add => .{
            .op = if (ops[u].isStore()) .str_index else .ldr_index,
            .lhs = reg(lhs[i]),
            .rhs = reg(rhs[i]),
            .shift = .{ .amount = if (ops[i] == .gep) @intCast(@ctz(f.insts.items(.aux)[i])) else 0 },
        },
        .bit_xor, .sub => .{
            .op = switch (ops[u]) {
                .bit_and => .bic,
                .bit_or => .orn,
                .bit_xor => .eon,
                else => .minus,
            },
            .lhs = reg(if (rhs[u] == i) lhs[u] else rhs[u]),
            .rhs = reg(if (ops[i] == .sub) rhs[i] else lhs[i]),
        },
        // The low bits, moved up over zeros: a field that starts at bit 0 and turns down through the end of the word.
        .bit_and => .{
            .op = .ubfx,
            .rhs = reg(lhs[i]),
            .shift = .{ .amount = 0 -% turn(f, u).? },
            .field_end = @intCast(@min(@ctz(~f.constValueAt(rhs[i])), 64 - @as(u7, turn(f, u).?)) - 1),
        },
        .shl, .lsr, .ror => if (ops[u] == .asr) .{
            .op = .sbfx,
            .rhs = reg(lhs[i]),
            // Up by one number and down by another: a field that ends where the first shift lets it.
            .shift = .{ .amount = turn(f, u).? -% turn(f, i).? },
            .field_end = 63 - turn(f, i).?,
        } else .{
            .op = alu(ops[u]).?,
            .lhs = reg(if (rhs[u] == i) lhs[u] else rhs[u]),
            .rhs = reg(lhs[i]),
            .shift = .{ .amount = @intCast(f.constValueAt(rhs[i])), .how = switch (ops[i]) {
                .shl => .lsl,
                .lsr => .lsr,
                else => .ror,
            } },
        },
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => .{
            .op = if (ops[u] == .branch) .cmp_branch else .cmp_select,
            .lhs = reg(i),
        },
        else => unreachable,
    };
    if (inst.op == .and_ and inst.shift.how == .lsr and ops[inst.lhs.id()] == .const_u64) {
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

/// Makes comparisons that only `root` puts together one sequence, at the branch or the select that reads `root` if
/// their operands are still there, and otherwise at `root`.
fn joinConditions(
    m: *mir.MFunc,
    f: *const Function,
    a: regalloc.Allocation,
    scalars: []const Scalar,
    first: u32,
    root: u32,
    end: u32,
) bool {
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    if (!joined.isJoin(ops[root])) return false;
    var nodes: [2 * joined.most - 1]u32 = undefined;
    nodes[0] = root;
    var n: usize = 1;
    // Sums that made one of the comparisons as their carry.
    var sums: [joined.most]u32 = undefined;
    var carries: usize = 0;
    var k: usize = 0;
    while (k < n) : (k += 1) {
        const v = nodes[k];
        if (joined.isComparison(ops[v])) continue;
        for ([_]u32{ lhs[v], rhs[v] }) |x| {
            if (n == nodes.len or x < first or x >= root or a.use_count[x] != 1) return false;
            if (scalars.len != 0 and scalars[x] != .ordinary) return false;
            if (!joined.isJoin(ops[x]) and !joined.isComparison(ops[x])) return false;
            if (chainOf(m, first, x)) |sum| {
                // Longer chains own their comparisons. In particular a saved
                // overflow flag has no XORs or AND left to compare again.
                if (sum + 1 != x or m.get(sum).result != reg(x)) return false;
                sums[carries] = sum;
                carries += 1;
            }
            nodes[n] = x;
            n += 1;
        }
    }
    if (!joined.possible(f, root)) return false;
    if (!share(m, f, a, scalars, nodes[0..n], end)) {
        if (!lasts(m, f, a, nodes[0..n], root)) return false;
        for (nodes[1..n]) |v| m.set(v, .{ .op = .folded });
        m.set(root, .{ .op = .cmp_value });
    }
    // The sequence compares for itself. A sum that still wrote its carry could write over what the sequence reads.
    for (sums[0..carries]) |sum| m.set(sum, .{ .op = .expand });
    return true;
}

/// The sum or difference that computes row `x` along with itself.
fn chainOf(m: *const mir.MFunc, first: u32, x: u32) ?u32 {
    var i = x;
    while (i > first and x - i < longest_chain) {
        i -= 1;
        switch (m.op(i)) {
            .adds_adc, .subs_sbc, .signed_value => return if (m.get(i).result.id() >= x) i else null,
            else => {},
        }
    }
    return null;
}

/// How far a comparison looks for its readers, and how many it can have.
const reader_distance = 256;
const most_readers = 16;

/// If only selects and branches of this block read `nodes[0]`, they ask the flags, and its truth value needs no
/// register. The comparison is made at the first reader, and again at one before which the flags were lost. If its
/// operands are gone by the first reader, it is made where it stands.
fn share(
    m: *mir.MFunc,
    f: *const Function,
    a: regalloc.Allocation,
    scalars: []const Scalar,
    nodes: []const u32,
    end: u32,
) bool {
    const root = nodes[0];
    const ops = f.insts.items(.op);
    const uses = a.use_count[root];
    if (uses == 0 or uses > most_readers) return false;
    var readers: [most_readers]struct { row: u32, compares: bool } = undefined;
    var n: usize = 0;
    var made: usize = 0;
    var early = false;
    var kept = true;
    var u = root;
    while (n < uses) {
        u += 1;
        if (u >= end or u - root > reader_distance) return false;
        if (!reads(f, scalars, u, root)) {
            kept = kept and keepsFlags(m, f, scalars, u);
            continue;
        }
        var compares = false;
        if (!kept or n == 0) {
            compares = lasts(m, f, a, nodes, u);
            if (!compares and (!kept or !lasts(m, f, a, nodes, root))) return false;
            early = early or !compares;
            made += 1;
        }
        readers[n] = .{ .row = u, .compares = compares };
        n += 1;
        kept = true;
    }
    // Asking a register costs one compare too, so another comparison may not be more than that.
    if (made > 1 and !(nodes.len == 1 and oneWord(f, a, root))) return false;
    for (nodes) |v| m.set(v, .{ .op = .folded });
    if (early) m.set(root, .{ .op = .cmp_flags });
    for (readers[0..n]) |r| m.set(r.row, .{
        .op = if (ops[r.row] == .branch)
            (if (r.compares) .cmp_branch else .flag_branch)
        else if (r.compares)
            .cmp_select
        else
            .flag_select,
        .lhs = reg(root),
    });
    return true;
}

/// A value of one more than another, or its negative or its inverse, that only one select reads: the select computes
/// it.
fn change(
    m: *mir.MFunc,
    f: *const Function,
    a: regalloc.Allocation,
    scalars: []const Scalar,
    first: u32,
    end: u32,
) void {
    const x = f.insts.slice();
    var v = first;
    while (v < end) : (v += 1) {
        const row = m.get(v);
        switch (row.op) {
            .extr, .adds_adc, .subs_sbc => {
                v = row.result.id();
                continue;
            },
            .expand => {},
            .add, .sub, .eor => if (whole(m, v)) continue,
            else => continue,
        }
        if (a.use_count[v] != 1) continue;
        const u = a.single_user[v];
        if (u <= v or u >= end or x.items(.op)[u] != .select or x.items(.lhs)[u] == v) continue;
        if (scalars.len != 0 and (scalars[v] != .ordinary or scalars[u] != .ordinary)) continue;
        const other = if (x.items(.rhs)[u] == v) x.items(.aux)[u] else x.items(.rhs)[u];
        if (m.op(other) == .folded) continue;
        const of = (arithmetic.Changed.init(f, v) orelse continue).of;
        if (survive(m, f, a, .{ of, of }, v, u, &.{})) m.set(v, .{ .op = .folded });
    }
}

/// The overflow flag answers the sign test of a sum or difference. Only the
/// two XORs and the AND must be private. Save the answer for later readers.
fn signedCheck(
    m: *mir.MFunc,
    f: *const Function,
    a: regalloc.Allocation,
    scalars: []const Scalar,
    i: u32,
    end: u32,
) bool {
    if (end - i < 6) return false;
    const cmp = i + 4;
    const user = cmp + 1;
    if (ssa.overflow.group(f, i, cmp) == null) return false;
    for (i + 1..user) |j| {
        if (j != cmp and a.use_count[j] != 1) return false;
        if (whole(m, @intCast(j))) return false;
        if (scalars.len != 0 and scalars[j] != .ordinary) return false;
    }
    if (a.use_count[cmp] != 1 or !reads(f, scalars, user, cmp)) {
        m.set(i, .{ .op = .signed_value, .result = reg(cmp) });
        return true;
    }
    const ops = f.insts.items(.op);
    m.set(i, .{ .op = if (ops[i] == .sub) .subs_flags else .adds_flags, .result = reg(cmp) });
    m.set(user, .{ .op = if (ops[user] == .branch) .flag_branch else .flag_select, .lhs = reg(cmp) });
    return true;
}

/// Whether only selects and one branch of this block read `carry`, and all of them still find the flags of the sum
/// before it. They ask these then.
fn shareCarry(
    m: *mir.MFunc,
    f: *const Function,
    a: regalloc.Allocation,
    scalars: []const Scalar,
    carry: u32,
    end: u32,
) bool {
    const uses = a.use_count[carry];
    if (uses == 0 or uses > most_readers) return false;
    var rows: [most_readers]u32 = undefined;
    var n: usize = 0;
    var u = carry;
    while (n < uses) {
        u += 1;
        if (u >= end or u - carry > reader_distance) return false;
        if (reads(f, scalars, u, carry)) {
            rows[n] = u;
            n += 1;
        } else if (!keepsFlags(m, f, scalars, u)) return false;
    }
    const ops = f.insts.items(.op);
    for (rows[0..n]) |row| {
        m.set(row, .{ .op = if (ops[row] == .branch) .flag_branch else .flag_select, .lhs = reg(carry) });
    }
    return true;
}

/// Whether `u` takes `v` as its condition and as nothing else.
fn reads(f: *const Function, scalars: []const Scalar, u: u32, v: u32) bool {
    const x = f.insts.get(u);
    if (x.lhs != v or (scalars.len != 0 and scalars[u] != .ordinary)) return false;
    return x.op == .branch or (x.op == .select and x.rhs != v and x.aux != v);
}

/// Whether the comparison `v` is a single instruction where its operands are.
fn oneWord(f: *const Function, a: regalloc.Allocation, v: u32) bool {
    var constants: usize = 0;
    for ([_]u32{ f.insts.items(.lhs)[v], f.insts.items(.rhs)[v] }) |x| switch (a.locs[x].tag) {
        .reg => {},
        .remat => {
            if (arithmetic.Field.init(f, v, f.constValueAt(x), false) == null) return false;
            constants += 1;
        },
        else => return false,
    };
    return constants < 2;
}

/// Whether the flags are after row `i` what they were before it. A select or a branch that asks is not in question
/// here.
pub fn keepsFlags(m: *const mir.MFunc, f: *const Function, scalars: []const Scalar, i: u32) bool {
    if (scalars.len != 0) switch (scalars[i]) {
        .ordinary => {},
        .dead => return true,
        else => return false,
    };
    return switch (m.op(i)) {
        .folded,
        .add,
        .sub,
        .and_,
        .orr,
        .eor,
        .ubfx,
        .sbfx,
        .bic,
        .orn,
        .eon,
        .minus,
        .extr,
        .ldr_index,
        .str_index,
        .fp,
        => true,
        .cmp_branch,
        .cmp_select,
        .cmp_value,
        .cmp_flags,
        .flag_branch,
        .flag_select,
        .neon,
        .adds_flags,
        .subs_flags,
        .signed_value,
        .adds_adc,
        .subs_sbc,
        => false,
        .expand => switch (f.insts.items(.op)[i]) {
            .nop, .const_u64, .stack_alloc, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .copy, .reinterpret => true,
            .add, .sub, .mul, .umulh, .smulh, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .ror, .ror32 => true,
            .gep, .load8, .load16, .load32, .load64, .store8, .store16, .store32, .store64 => true,
            else => false,
        },
    };
}

/// Whether both sides of every comparison among `nodes` are still there at `u`.
fn lasts(m: *const mir.MFunc, f: *const Function, a: regalloc.Allocation, nodes: []const u32, u: u32) bool {
    for (nodes) |v| {
        const x = f.insts.get(v);
        if (joined.isComparison(x.op) and !survive(m, f, a, .{ x.lhs, x.rhs }, v, u, nodes)) return false;
    }
    return true;
}

fn vectorAddrFold(
    f: *const Function,
    a: regalloc.Allocation,
    first: u32,
    u: u32,
    v: ValueId,
) ?struct { base: ValueId, imm12: u12 } {
    if (v < first or v >= u or a.use_count[v] != 1 or a.single_user[v] != u) return null;
    const inst = f.insts.get(v);
    var base: ValueId = undefined;
    var off_bytes: u64 = 0;
    if (inst.op == .gep) {
        if (f.insts.items(.op)[inst.rhs] != .const_u64) return null;
        off_bytes = std.math.mul(u64, f.constValueAt(inst.rhs), inst.aux) catch return null;
        base = inst.lhs;
    } else if (inst.op == .add) {
        if (f.insts.items(.op)[inst.rhs] == .const_u64) {
            base = inst.lhs;
            off_bytes = f.constValueAt(inst.rhs);
        } else if (f.insts.items(.op)[inst.lhs] == .const_u64) {
            base = inst.rhs;
            off_bytes = f.constValueAt(inst.lhs);
        } else return null;
    } else return null;
    if ((off_bytes & 15) != 0 or (off_bytes >> 4) > 4095) return null;
    const tag = a.locs[base].tag;
    if (tag != .remat and tag != .stack_obj and !a.holds(base, u)) {
        for (a.locs[v + 1 .. u]) |gap| if (gap.tag != .remat) return null;
    }
    return .{ .base = base, .imm12 = @intCast(off_bytes >> 4) };
}

fn vector(
    m: *mir.MFunc,
    f: *const Function,
    a: regalloc.Allocation,
    first: u32,
    i: u32,
    op: ssa.VectorOp,
    slots: []const u5,
) mir.Vector {
    var v = mir.Vector{ .op = op };
    if (op == .cas128) return v;
    const args = f.callArgsOf(i);
    if (args.len != op.arity()) return v; // The emitter rejects the malformed call.
    if (slots.len != 0) {
        if (!op.scalarInput(0)) v.lhs = slots[args[0]];
        if (op.binary() and !op.scalarInput(1)) v.rhs = slots[args[1]];
        if (op == .vcode3) v.third = slots[args[2]];
        if (op.vectorResult()) v.dst = slots[args[args.len - 1]];
    }
    if (!op.scalarInput(0)) {
        if (v.lhs == 0) {
            if (vectorAddrFold(f, a, first, i, args[0])) |fold| {
                m.set(args[0], .{ .op = .folded });
                m.rows.items(.lhs)[i] = reg(fold.base);
                v.lhs_off = fold.imm12;
            }
        }
        if (op.binary() and v.rhs == 0) {
            if (vectorAddrFold(f, a, first, i, args[1])) |fold| {
                m.set(args[1], .{ .op = .folded });
                m.rows.items(.rhs)[i] = reg(fold.base);
                v.rhs_off = fold.imm12;
            }
        }
    }
    return v;
}

// Select virtual operands before allocating physical locations. A possible
// v0 edge can cross only plain integer ALU rows. Calls, control flow,
// memory and unrelated FP/vector operations end the search.
pub fn prepare(m: *mir.MFunc, f: *const Function) void {
    m.begin(0, @intCast(f.insts.len));
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    for (f.blocks.items) |body| {
        var previous: ?u32 = null;
        var i = body.inst_start + 1;
        while (i < body.inst_end) : (i += 1) {
            if (alu(ops[i])) |op| {
                m.set(i, .{ .op = op, .lhs = reg(lhs[i]), .rhs = reg(rhs[i]) });
                continue;
            }
            if (float(f, i)) |value| {
                m.set(i, value);
                if (previous) |p| {
                    const producer = &m.rows.items(.fp)[p];
                    if (i - p <= 7 and producer.bank == value.fp.bank and
                        ((value.lhs == reg(p)) != (value.rhs == reg(p))))
                        producer.distance = @intCast(i - p);
                }
                previous = i;
                continue;
            }
            previous = null;
            if (ops[i] == .vector or ops[i] == .syscall) {
                const aux = f.insts.items(.aux)[i];
                if (!ssa.VectorOp.isWideAny(aux)) {
                    if (ssa.VectorOp.decode(aux)) |op|
                        m.set(i, .{ .op = .neon, .vector = .{ .op = op } });
                }
            }
        }
    }
}

const Scalar = @import("emit.zig").Scalar;

// The checker sees the live range of v0 as one group. Integer operations
// in the gap must have register operands and distinct result locations.
fn forward(m: *mir.MFunc, a: regalloc.Allocation, scalars: []const Scalar, first: u32, end: u32) void {
    const floats = m.rows.items(.fp);
    var i = first;
    search: while (i < end) : (i += 1) {
        if (m.op(i) != .fp or floats[i].distance == 0) continue;
        const next = i + floats[i].distance;
        if (next >= end or a.use_count[i] != 1 or a.single_user[i] != next) continue;
        if (next != i + 1) {
            var homes: u32 = 0;
            var j = i;
            while (j <= next) : (j += 1) {
                if (j != i and j != next) {
                    if (scalars.len != 0 and scalars[j] != .ordinary) continue :search;
                    switch (m.op(j)) {
                        .add, .sub, .and_, .orr, .eor => if (whole(m, j)) continue :search,
                        else => continue :search,
                    }
                }
                const loc = a.locs[j];
                if (loc.tag != .reg) continue :search;
                const mask = @as(u32, 1) << @intCast(loc.val);
                if (homes & mask != 0) continue :search;
                homes |= mask;
            }
        }
        floats[i].forward = true;
        i = next;
    }
}

pub fn block(
    m: *mir.MFunc,
    f: *const Function,
    a: regalloc.Allocation,
    scalars: []const Scalar,
    vectors: *const vector_homes.Given,
    first: u32,
    end: u32,
) void {
    if (m.rows.len == 0) prepare(m, f);
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    var i = first;
    var has_fp = false;
    while (i < end) : (i += 1) {
        if (scalars.len != 0 and scalars[i] != .ordinary) continue;
        switch (ops[i]) {
            .u64_to_f64,
            .i64_to_f64,
            .float_resize,
            .fcmp_eq,
            .fcmp_ne,
            .fcmp_lt,
            .fcmp_le,
            .f64_to_u64,
            .f64_to_i64,
            => has_fp = true,
            else => {},
        }
        switch (m.op(i)) {
            .fp => {
                has_fp = true;
                continue;
            },
            .neon => {
                const v = &m.rows.items(.vector)[i];
                v.* = vector(m, f, a, first, i, v.op, vectors.registers);
                continue;
            },
            .add, .sub, .and_, .orr, .eor => if (whole(m, i)) {
                _ = scaled(m, f, a, i, end);
                continue;
            },
            .expand => {},
            .folded,
            .cmp_branch,
            .cmp_select,
            .cmp_value,
            .cmp_flags,
            .flag_branch,
            .flag_select,
            .ldr_index,
            .str_index,
            .ubfx,
            .sbfx,
            .bic,
            .orn,
            .eon,
            .minus,
            .extr,
            .adds_flags,
            .subs_flags,
            .signed_value,
            .adds_adc,
            .subs_sbc,
            => continue,
        }
        if (joinConditions(m, f, a, scalars, first, i, end)) continue;
        if (joined.isComparison(ops[i]) and share(m, f, a, scalars, &.{i}, end)) continue;
        if (extract(f, a, i, end)) |x| {
            m.set(i, .{
                .op = .extr,
                .lhs = reg(x.hi),
                .rhs = reg(x.lo),
                .result = reg(x.last),
                .shift = .{ .amount = x.amount },
            });
            i = x.last;
            continue;
        }
        if (schedule(m, f, a, i, end)) continue;
        if ((ops[i] == .add or ops[i] == .sub) and signedCheck(m, f, a, scalars, i, end)) {
            i += 4;
            continue;
        }
        if (chain(f, a.use_count, i, end)) |c| {
            // An earlier shift can already have been folded into a high input.
            // Its register is then unavailable to the ordinary carry emitter.
            var j = i + 1;
            while (j <= c.last) : (j += 1) {
                if (scalars.len != 0 and scalars[j] != .ordinary) break;
                if (whole(m, j)) break;
            }
            if (j <= c.last) {
                m.rows.items(.op)[i] = .expand;
                continue;
            }
            const difference = ops[i] == .sub;
            if (c.last == i + 1 and shareCarry(m, f, a, scalars, c.last, end)) {
                m.set(i, .{ .op = if (difference) .subs_flags else .adds_flags });
                i = c.last;
                continue;
            }
            // Where nothing adds the carry it is a question, and a comparison answers it where the flags are gone.
            if (c.last == i + 1 and !difference and asked(f, a.use_count, c.last, end)) {
                m.rows.items(.op)[i] = .expand;
                continue;
            }
            m.set(i, .{
                .op = if (difference) .subs_sbc else .adds_adc,
                .lhs = reg(c.x orelse ssa.NONE),
                .rhs = reg(c.y orelse ssa.NONE),
                .result = reg(c.last),
            });
            i = c.last;
            continue;
        }
        if (m.op(i) != .expand and (a.locs[lhs[i]].tag != .reg or a.locs[rhs[i]].tag != .reg))
            m.rows.items(.op)[i] = .expand;
    }
    change(m, f, a, scalars, first, end);
    if (has_fp) {
        forward(m, a, scalars, first, end);
        @import("../regalloc.zig").floatSlots(m, f, a, vectors, first, end);
        if (vectors.words != 0) multiplyLanes(m, f, a, first, end);
    }
}

/// A broadcast into a private home is redundant when every read can take
/// lane zero of the original scalar. Never extend a scalar's live range
/// or exchange operands (the order matters for NaNs).
fn multiplyLanes(m: *mir.MFunc, f: *const Function, a: regalloc.Allocation, first: u32, end: u32) void {
    const plans = m.rows.items(.vector);
    const ops = f.insts.items(.op);
    // Bound the cost even for interleaved broadcasts with escaping addresses.
    var budget: usize = 32 * @as(usize, end - first);
    var i = first;
    while (i < end) : (i += 1) {
        if (m.op(i) != .neon or plans[i].op != .vsplat64 or plans[i].dst == 0) continue;
        const args = f.callArgsOf(i);
        if (args.len != 2) continue;
        const scalar = args[0];
        const home = args[1];
        if (scalar < first or scalar >= i or home != i - 1 or ops[home] != .stack_alloc) continue;
        const d = arithmetic.floatHome(a.locs[scalar]) orelse continue;
        const last = a.alive.last[home];
        if (last <= i or last >= end or last >= a.alive.last[scalar]) continue;
        if (last - i > budget) return;
        budget -= last - i;
        var accounted: u32 = 1; // The broadcast itself writes the home.
        var j = i + 1;
        while (j <= last) : (j += 1) {
            if (m.op(j) != .neon or plans[j].op != .vmul_f64x2) continue;
            if (plans[j].rhs == plans[i].dst and f.callArgsOf(j)[1] == home) accounted += 1;
        }
        if (accounted != a.use_count[home]) continue;
        assert(accounted >= 2);
        m.rows.items(.op)[i] = .folded;
        j = i + 1;
        while (j <= last) : (j += 1) {
            if (m.op(j) != .neon or plans[j].op != .vmul_f64x2 or f.callArgsOf(j)[1] != home) continue;
            assert(plans[j].rhs == plans[i].dst);
            plans[j].rhs = d;
            plans[j].rhs_lane_zero = true;
        }
    }
}

test "native MFunc brings repeated floating inputs into the bank once" {
    const t = std.testing;
    const enc = @import("enc.zig");
    const a = t.allocator;
    var module: ssa.Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "reuse", &.{ .f64, .f64 }, .f64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const product = try b.fmul(x, y);
    const sum = try b.fadd(y, x);
    const diff = try b.fsub(x, y);
    try b.ret(try b.fadd(try b.fmul(product, sum), diff));
    _ = try module.addFunction(a, try b.finish());
    var image = try @import("../aarch64.zig").compileModule(a, &module, .native, .{});
    defer image.deinit(a);
    const words = image.words.items[0..image.code_words];
    var moves: usize = 0;
    // The separate return transfer to d0 is not an input.
    var last = words.len;
    while (last != 0 and words[last - 1] & 0xffe0_fc00 != enc.faddD(0, 0, 0)) last -= 1;
    try t.expect(last != 0);
    for (words[0..last]) |w| {
        if (w & 0xffff_fc00 == enc.fmovGprToD(0, 0)) moves += 1;
    }
    try t.expectEqual(2, moves);
    const builtin = @import("builtin");
    if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
        var arena = try @import("../jit.zig").JitArena.load(a, &image);
        defer arena.deinit();
        const run = try arena.getFn(*const fn (f64, f64) callconv(.c) f64, 0);
        try t.expectEqual(@as(f64, 83), run(3, 4));
        try t.expectEqual(@as(f64, -22), run(-2, 4));
    }
}

test "native MFunc keeps v0 over independent integer arithmetic without reordering" {
    const t = std.testing;
    const builtin = @import("builtin");
    const enc = @import("enc.zig");
    const a = t.allocator;
    var module: ssa.Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "mixed", &.{ .f64, .f64, .u64, .u64, .ptr }, .f64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const p = try b.param(2);
    const q = try b.param(3);
    const out = try b.param(4);
    const product = try b.fmul(x, y);
    const sum = try b.add(p, q);
    const result = try b.fsub(x, product);
    try b.store64(out, sum, 0);
    try b.ret(result);
    _ = try module.addFunction(a, try b.finish());

    var image = try @import("../aarch64.zig").compileModule(a, &module, .native, .{});
    defer image.deinit(a);
    const words = image.words.items[0..image.code_words];
    const start = mem.findScalar(u32, words, enc.fmulD(0, 0, 1)) orelse return error.NoProduct;
    try t.expect(start + 3 < words.len);
    try t.expectEqual(enc.addReg(0, 0, 0), words[start + 1] & 0xffe0_fc00);
    try t.expectEqual(enc.fsubD(0, 1, 0), words[start + 3]);
    if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
        var arena = try @import("../jit.zig").JitArena.load(a, &image);
        defer arena.deinit();
        const run = try arena.getFn(*const fn (f64, f64, u64, u64, *u64) callconv(.c) f64, 0);
        var got: u64 = undefined;
        try t.expectEqual(@as(f64, -9), run(3, 4, 9, 5, &got));
        try t.expectEqual(14, got);
    }
}

test "native MFunc retains both blocks and refuses shared or interrupted FP chains" {
    const t = std.testing;
    for ([_]bool{ false, true }) |shared| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "chain", &.{ .f64, .f64, .u64, .u64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const p = try b.param(2);
        const q = try b.param(3);
        const start = try b.fsub(x, y);
        const tail = try b.createBlock();
        try b.jump(tail);
        b.switchToBlock(tail);
        const product = try b.fmul(start, y);
        if (shared) {
            _ = try b.add(p, q);
        } else {
            _ = try b.call(0, .f64, &.{ x, y, p, q });
        }
        const result = try b.fsub(x, product);
        try b.ret(if (shared) try b.fadd(product, result) else result);
        const f = try b.finish();
        var m = try mir.MFunc.init(a, f.blocks.items);
        defer m.deinit(a);
        prepare(&m, &f);
        const ops = f.insts.items(.op);
        const first: u32 = @intCast(mem.findScalar(Op, ops, .fsub).?);
        const mul: u32 = @intCast(mem.findScalar(Op, ops, .fmul).?);
        try t.expect(m.op(first) == .fp and m.op(mul) == .fp);
        try t.expectEqual(@as(u3, if (shared) 2 else 0), m.get(mul).fp.distance);
        const allocation = try regalloc.allocate(a, &f, .native, null);
        for (f.blocks.items) |body|
            block(&m, &f, allocation, &.{}, &.{}, body.inst_start + 1, body.inst_end);
        try t.expect(m.get(first).fp.op == .sub and !m.get(mul).fp.forward);
        if (!shared) {
            const loc = allocation.locs[mul];
            try t.expect(loc.tag != .reg or loc.val < @import("../regalloc_check.zig").FP);
        }
    }
}

test "native MFunc FP bank reuses two simultaneous shared results without transfers" {
    const t = std.testing;
    const builtin = @import("builtin");
    const enc = @import("enc.zig");
    const a = t.allocator;
    inline for (.{ f32, f64 }) |T| {
        const ty: ssa.IrType = if (T == f32) .f32 else .f64;
        var module: ssa.Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "shared", &.{ ty, ty }, ty);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const product = try b.fmul(x, y);
        const sum = try b.fadd(x, y);
        const difference = try b.fsub(product, sum);
        const ratio = try b.fdiv(product, sum);
        try b.ret(try b.fadd(difference, ratio));
        _ = try module.addFunction(a, try b.finish());

        var image = try @import("../aarch64.zig").compileModule(a, &module, .native, .{});
        defer image.deinit(a);
        const words = image.words.items[0..image.code_words];
        // Both operations read the same two live registers in the same order.
        const op_mask = ~@as(u32, 0x001f_03ff);
        const sub = enc.precision(enc.fsubD(0, 0, 0), T == f32);
        const div = enc.precision(enc.fdivD(0, 0, 0), T == f32);
        for (words[0 .. words.len - 1], words[1..]) |one, two| {
            if (one & op_mask != sub or two & op_mask != div) continue;
            const left: u5 = @truncate(one >> 5);
            const right: u5 = @truncate(one >> 16);
            try t.expect(left >= 2 and left <= 7 and right >= 2 and right <= 7 and left != right);
            try t.expectEqual(one & 0x001f_03e0, two & 0x001f_03e0);
            break;
        } else return error.MissingSharedOperands;
        if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
            var arena = try @import("../jit.zig").JitArena.load(a, &image);
            defer arena.deinit();
            const run = try arena.getFn(*const fn (T, T) callconv(.c) T, 0);
            try t.expectEqual(@as(T, 8.875), run(3, 5));
            try t.expectEqual(@as(T, -14), run(-2, 4));
        }
    }
}
