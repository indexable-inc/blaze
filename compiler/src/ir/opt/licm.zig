//! Move invariants in stable SSA order. Compact once at the pass boundary.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Order = ssa.order;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Allocator = std.mem.Allocator;
const NONE = ssa.NONE;
const mem = std.mem;
const testing = std.testing;
const memory_ssa = @import("memory_ssa.zig");
const assert = std.debug.assert;

pub fn runLicm(allocator: Allocator, func: *ssa.Function) !bool {
    if (func.blocks.items.len < 2) return false;
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    return runLicmWithScratch(allocator, func, arena.allocator());
}

fn invariantOperands(inst: ssa.Inst, owner: []const ssa.BlockId, inside: Bitset) bool {
    var inputs = inst.directOperands();
    while (inputs.next()) |input| if (inside.get(owner[input.value])) return false;
    return true;
}

fn earlier(nums: []const u32, a: u32, b: u32) bool {
    return nums[a] < nums[b];
}

/// Peels loop-local shared frozen Borrow `copy` instructions (such as inlined `&T` comparisons on an
/// invariant `&T` or stack slot) until reaching a pointer defined outside the loop. Never peels `Known`
/// copies, mutable/exclusive borrows, non-frozen (interior-mutable) borrows, or borrows whose proven
/// byte span is narrower than the load access.
fn peelLoopBorrows(
    func: *const ssa.Function,
    start: u32,
    offset: u32,
    width: u32,
    owner: []const u32,
    inside: Bitset,
) ?u32 {
    var cur = start;
    for (0..8) |_| {
        const x = func.insts.get(cur);
        if (x.op != .copy or x.lhs >= func.insts.len) return null;
        const proof = ssa.Borrow.decode(x) orelse return null;
        if (!proof.frozen or proof.exclusive) return null;
        if (!proof.counted and proof.bytes != 0) {
            const end = std.math.add(u64, offset, width) catch return null;
            if (end > proof.whole()) return null;
        }
        cur = x.lhs;
        if (!inside.get(owner[cur])) return cur;
    }
    return null;
}

/// Walks direct pointer derivation (non-Borrow `copy`, constant `add`/`sub`/`gep` — never `reinterpret`
/// ptr<->int casts) from `ptr` to `root`, returning the known byte offset or `null`.
fn directOffsetFrom(func: *const ssa.Function, ptr: u32, root: u32) ?u64 {
    var cur = ptr;
    var at: u64 = 0;
    for (0..64) |_| {
        if (cur == root) return at;
        if (cur >= func.insts.len) return null;
        const ty = func.insts.items(.ty)[cur];
        if (ty != .ptr and ty != .u64) return null;
        const x = func.insts.get(cur);
        switch (x.op) {
            .copy => {
                if (ssa.Borrow.decode(x) != null) return null;
                cur = x.lhs;
            },
            .add => if (x.rhs < func.insts.len and func.insts.items(.op)[x.rhs] == .const_u64) {
                at +%= func.constValueAt(x.rhs);
                cur = x.lhs;
            } else if (x.lhs < func.insts.len and func.insts.items(.op)[x.lhs] == .const_u64) {
                at +%= func.constValueAt(x.lhs);
                cur = x.rhs;
            } else return null,
            .sub => if (x.rhs < func.insts.len and func.insts.items(.op)[x.rhs] == .const_u64) {
                at -%= func.constValueAt(x.rhs);
                cur = x.lhs;
            } else return null,
            .gep => if (x.rhs < func.insts.len and func.insts.items(.op)[x.rhs] == .const_u64) {
                at +%= func.constValueAt(x.rhs) *% x.aux;
                cur = x.lhs;
            } else return null,
            else => return null,
        }
    }
    return null;
}

/// Whether `access` reads within the byte range of an inlined `&T` (`Borrow.frozen`, non-slice)
/// defined outside the loop and dominating `pre`. This establishes the borrow's byte range and
/// dominance for speculation safety; loop writes must still be checked separately because an
/// inlined borrow may have escaped its original scope.
fn isScopedFrozen(
    func: *const ssa.Function,
    access: memory_ssa.Access,
    pre: u32,
    tree: *const ssa.DomInfo,
    owner: []const u32,
) bool {
    if (access.base != .scoped) return false;
    const base_off = directOffsetFrom(func, access.ptr, access.root) orelse return false;
    const proof = func.borrow(access.root) orelse return false;
    if (!proof.frozen or proof.counted or proof.alignment == 0) return false;
    const at = std.math.add(u64, base_off, access.offset) catch return false;
    if (at > proof.whole() or access.width > proof.whole() - at) return false;
    return tree.dominates(owner[access.root], pre);
}

/// True when `slot` is a `stack_alloc` guaranteed allocated strictly after `root` in `def_b`.
fn isFreshSlotAfterRoot(
    order: *Order,
    tree: *const ssa.DomInfo,
    def_b: u32,
    root: u32,
    slot: u32,
) bool {
    const slot_b = order.owner[slot];
    if (slot_b != def_b) return tree.dominates(def_b, slot_b);
    var it = order.body(def_b);
    var past_root = false;
    while (it.next()) |k| {
        if (k == root) {
            past_root = true;
        } else if (k == slot) {
            return past_root;
        }
    }
    return false;
}

/// Proves that a dominating scoped frozen borrow `access.root` remains dereferenceable and
/// race-free at the end of `pre`, even if the loop executes zero trips: every block reachable
/// backwards from `pre` before `def_b = order.owner[access.root]` contains no call, atomic,
/// trap, or store that could free, synchronize a race on, or overwrite the borrowed bytes.
fn scopedSafeAtPre(
    func: *const ssa.Function,
    access: memory_ssa.Access,
    pre: u32,
    tree: *const ssa.DomInfo,
    order: *Order,
    private: *const memory_ssa.Private,
    spec_seen: Bitset,
    spec_queue: []u32,
) bool {
    const memory = memory_ssa;
    const root = access.root;
    const def_b = order.owner[root];
    assert(tree.dominates(def_b, pre));
    assert(spec_queue.len >= func.blocks.items.len);
    const ops = func.insts.items(.op);

    var head: usize = 0;
    var tail: usize = 0;
    spec_seen.set(pre);
    spec_queue[tail] = pre;
    tail += 1;
    defer for (spec_queue[0..tail]) |b| spec_seen.clear(b);

    while (head < tail) : (head += 1) {
        const cur = spec_queue[head];
        if (cur == def_b) continue;
        const preds = func.predsOf(cur);
        if (preds.len == 0) return false;
        for (preds) |p| {
            if (tree.idom[p] == NONE) continue;
            if (!tree.dominates(def_b, p)) return false;
            if (!spec_seen.testAndSet(p)) {
                assert(tail < spec_queue.len);
                spec_queue[tail] = p;
                tail += 1;
            }
        }
    }
    if (!spec_seen.get(def_b)) return false;

    var saw_root = false;
    for (spec_queue[0..tail]) |blk_id| {
        var past_root = blk_id != def_b;
        var it = order.body(blk_id);
        while (it.next()) |k| {
            if (!past_root) {
                if (k == root) {
                    past_root = true;
                    saw_root = true;
                }
                continue;
            }
            const op = ops[k];
            if (!op.isSideEffecting()) continue;
            if (!op.isStore() or op.accessWidth() == 0) return false;
            const st = func.insts.get(k);
            const st_acc = memory.Access.init(func, st.lhs, st.aux, op.accessWidth());
            if (private.alone(func, st_acc) and
                !memory.Private.sameRoot(func, st_acc.origin.from, access.origin.from))
            {
                continue;
            }
            if (st_acc.base == .slot and
                ops[st_acc.origin.from] == .stack_alloc and
                isFreshSlotAfterRoot(order, tree, def_b, root, st_acc.origin.from))
            {
                continue;
            }
            return false;
        }
    }
    return saw_root;
}

/// Scratch is reset by the caller between passes.
pub fn runLicmWithScratch(a: Allocator, func: *ssa.Function, scratch: Allocator) !bool {
    return runLicmWithFacts(a, func, scratch, &.{});
}

pub fn runLicmWithFacts(a: Allocator, func: *ssa.Function, scratch: Allocator, callees: ssa.CalleeFacts) !bool {
    return runLicmWithModule(a, func, scratch, callees, null);
}

pub fn runLicmWithModule(
    _: Allocator,
    func: *ssa.Function,
    scratch: Allocator,
    callees: ssa.CalleeFacts,
    module: ?*const ssa.Module,
) !bool {
    const blocks = func.blocks.items;
    if (blocks.len < 2) return false;
    // Cold-block layout creates backward edges even in acyclic functions.
    // A movable loop also needs a jump preheader entering a join.
    var backward = false;
    var preheader = false;
    for (blocks, 0..) |blk, b| {
        for (func.predsOf(@intCast(b))) |p| {
            backward = backward or p >= b;
            if (blk.preds_len > 1 and func.insts.items(.op)[blocks[p].inst_end - 1] == .jump) preheader = true;
        }
        if (backward and preheader) break;
    } else return false;

    const tree = try ssa.computeDominators(scratch, func);
    const body = try scratch.alloc(u32, blocks.len);
    const inside = try Bitset.init(scratch, blocks.len);
    const spec_seen = try Bitset.init(scratch, blocks.len);
    const spec_queue = try scratch.alloc(u32, blocks.len);
    var order = try Order.init(scratch, blocks, func.insts.len);
    const owner = order.owner;
    const memory = memory_ssa;
    const private = try memory.Private.init(scratch, func, callees, module);

    const ops = func.insts.items(.op);
    const aux = func.insts.items(.aux);
    // Outer loops first. Group every latch before testing memory effects.
    headers: for (tree.rpo_order[1..]) |h| {
        var pre: u32 = NONE;
        var count: usize = 1;
        var backedge = false;
        body[0] = h;
        inside.set(h);
        defer for (body[0..count]) |b| inside.clear(b);
        for (func.predsOf(h)) |p| {
            if (tree.dominates(h, p)) {
                backedge = true;
                if (!inside.testAndSet(p)) {
                    body[count] = p;
                    count += 1;
                }
            } else {
                if (pre != NONE or tree.idom[p] == NONE) continue :headers;
                pre = p;
            }
        }
        if (pre == NONE or !backedge) continue;
        const term = blocks[pre].inst_end - 1;
        if (ops[term] != .jump or aux[term] != h) continue;

        var cursor: usize = 1;
        while (cursor < count) : (cursor += 1) {
            for (func.predsOf(body[cursor])) |p| {
                if (tree.idom[p] == NONE or inside.testAndSet(p)) continue;
                body[count] = p;
                count += 1;
            }
        }
        const members = body[0..count];
        // Movable instructions never write. The dense scan remains valid
        // after an enclosing loop has lifted some of the original loads.
        const writes = memory.LoopWrites.collect(func, members, callees, module);
        const read_only = writes != null and writes.?.isReadOnly();

        // Dominators precede uses in RPO. Phis never move, so one sweep
        // computes the invariant fixed point even across block boundaries.
        mem.sortUnstable(u32, members, tree.rpo_num, earlier);
        // Follow the mandatory prefix of each iteration. A block reached
        // through only unconditional jumps executes even on a zero-trip exit.
        var mandatory = h;
        for (members) |b| {
            const blk = blocks[b];
            var instructions = order.body(b);
            while (instructions.next()) |i| {
                const inst = func.insts.get(i);
                const invariant = switch (inst.op) {
                    .udiv, .sdiv, .urem => read_only and b == mandatory and invariantOperands(inst, owner, inside),
                    // Only where every iteration has it: a test of the processor may stand before it.
                    .encoded => b == mandatory and for (func.callArgsOf(i)) |arg| {
                        if (inside.get(owner[arg])) break false;
                    } else true,
                    .vfma => b == mandatory and invariantOperands(inst, owner, inside),
                    .load8, .load16, .load32, .load64, .load128 => blk: {
                        const raw_ptr = inst.lhs;
                        const width = inst.op.accessWidth();
                        const ptr = if (inside.get(owner[raw_ptr]))
                            peelLoopBorrows(func, raw_ptr, inst.rhs, width, owner, inside) orelse break :blk false
                        else
                            raw_ptr;
                        assert(tree.dominates(owner[ptr], pre));
                        const access = memory.Access.init(
                            func,
                            ptr,
                            inst.rhs,
                            width,
                        );
                        if (access.literal(func)) {
                            func.insts.items(.lhs)[i] = ptr;
                            break :blk true;
                        }
                        const scoped_frozen = isScopedFrozen(func, access, pre, &tree, owner);
                        const load_with_ptr: ssa.Inst = .{
                            .op = inst.op,
                            .ty = inst.ty,
                            .lhs = ptr,
                            .rhs = inst.rhs,
                            .aux = inst.aux,
                        };
                        // Scoped borrows without a function-parameter frozen origin always run
                        // `writes.unchanged` so an inlined Borrow copy that escapes into a later
                        // caller loop cannot ignore aliasing stores. `writes.unchanged` still proves
                        // disjointness against same-scope exclusive borrows (including pointer
                        // induction phis) and unescaped local slots.
                        if (!access.frozen(func) and
                            (writes == null or !writes.?.unchanged(func, callees, &private, load_with_ptr)))
                        {
                            break :blk false;
                        }
                        if (b == mandatory) {
                            func.insts.items(.lhs)[i] = ptr;
                            break :blk true;
                        }
                        // Speculative stack loads also require an unescaped slot so zero-trip paths cannot race.
                        const safe_spec = (access.safe(func) and
                            (ops[access.origin.from] != .stack_alloc or private.alone(func, access))) or
                            (scoped_frozen and scopedSafeAtPre(
                                func,
                                access,
                                pre,
                                &tree,
                                &order,
                                &private,
                                spec_seen,
                                spec_queue,
                            ));
                        if (!safe_spec) break :blk false;
                        func.insts.items(.lhs)[i] = ptr;
                        break :blk true;
                    },
                    .call => movable: {
                        if (!ssa.Attributes.movable(callees, func, i)) break :movable false;
                        for (func.callArgsOf(i)) |arg| if (inside.get(owner[arg])) break :movable false;
                        break :movable true;
                    },
                    // Behind a branch a Known copy may say what only holds there; a Borrow copy belongs to
                    // one inlined call activation and must never widen across loop iterations.
                    .copy => (inst.rhs == NONE or (b == mandatory and ssa.Borrow.decode(inst) == null)) and
                        invariantOperands(inst, owner, inside),
                    else => inst.op.isPureValue() and invariantOperands(inst, owner, inside),
                };
                if (!invariant) {
                    // Even a disjoint store before a fault must remain observable.
                    if (inst.op.isSideEffecting()) mandatory = NONE;
                    switch (inst.op) {
                        .udiv,
                        .sdiv,
                        .urem,
                        .load8,
                        .load16,
                        .load32,
                        .load64,
                        .load128,
                        .memchr,
                        .peek128,
                        .sfi_load8,
                        .sfi_load64,
                        => mandatory = NONE,
                        else => {},
                    }
                    continue;
                }
                try instructions.moveToEnd(pre);
            }
            if (mandatory == b) {
                const end = blk.inst_end - 1;
                mandatory = if (ops[end] == .jump) aux[end] else NONE;
            }
        }
    }
    const links = order.links orelse return false;
    @import("rewrite.zig").compact(func, links, &.{}, &.{}, &.{});
    return true;
}

/// Three turns with two arrays, which are one if they `meet`. `data` is what they hold before and after.
fn run3(a: Allocator, f: *const ssa.Function, meet: bool, data: *[64]u64) !u64 {
    var module: ssa.Module = .{};
    defer module.deinit(a);
    _ = try module.addFunction(a, try f.clone(a));
    var i = ssa.Interp.init(a, &module, .{});
    const object = try i.allocate(@sizeOf(@TypeOf(data.*)), 8);
    for (data, 0..) |word, k| try i.store(.{ .slot = object }, @intCast(8 * k), 8, .{ .word = word });
    var other = object;
    if (!meet) other.off += 64;
    const got = try i.call(0, &.{ .{ .slot = object }, .{ .slot = other }, .{ .word = 3 } });
    for (data, 0..) |*word, k| word.* = try (try i.load(.{ .slot = object }, @intCast(8 * k), 8)).bits();
    return got.bits();
}

test "LICM keeps the entry memory version only across disjoint writes" {
    const a = testing.allocator;
    const Case = enum {
        exclusive_load,
        exclusive_store,
        independent_field,
        overlap,
        unknown,
        same_param,
        indirect,
        prior_store,
        fence,
        call,
        budget,
        frozen,
        short,
    };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        var b = try ssa.SsaBuilder.init(a, "version", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const source = try b.param(0);
        const dest = try b.param(if (case == .same_param) 0 else 1);
        const len = try b.param(2);
        const one = try b.constU64(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        if (case == .prior_store) try b.store64(dest, i, 0);
        const result = try b.add(try b.load64(source, 0), one);
        try b.branch(try b.cmp(.cmp_ult, i, len), body, exit);
        b.switchToBlock(body);
        switch (case) {
            .independent_field => try b.store32(source, i, 8),
            .overlap => try b.store32(source, i, 7),
            // The place is computed from `dest`, and `source` is exclusive, so it is not in what `source` points to.
            .indirect, .frozen, .short => try b.store64(try b.gep(dest, i, 8), i, 0),
            .fence => try b.atomicFence(),
            .call => _ = try b.call(0, .u64, &.{source}),
            .budget => for (0..memory_ssa.LoopWrites.max_defs + 1) |at|
                try b.store64(dest, i, @intCast(at * 8)),
            .exclusive_load, .exclusive_store, .unknown, .same_param, .prior_store => try b.store64(dest, i, 0),
        }
        try b.writeVar(0, body, try b.add(i, one));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(result);
        var f = try b.finish();
        defer f.deinit(a);
        f.param_noalias_mask = if (case == .unknown) 0 else if (case == .exclusive_store) 2 else 1;
        if (case == .frozen or case == .short) {
            f.param_noalias_mask = 0;
            f.insts.items(.rhs)[1] = @bitCast(ssa.Borrow{
                .input = 0,
                .frozen = true,
                .alignment = 8,
                .bytes = if (case == .short) 7 else 8,
            });
        }
        const moves = case == .exclusive_load or
            case == .exclusive_store or
            case == .independent_field or
            case == .indirect or
            case == .frozen;
        var data: [64]u64 = @splat(9);
        const compare = moves or case == .unknown;
        const expected = if (compare) try run3(a, &f, case == .unknown, &data) else 0;
        _ = try runLicm(a, &f);
        try ssa.validateFunc(a, &f, null);
        const target = f.blocks.items[if (moves) entry else header];
        const ops = f.insts.items(.op)[target.inst_start..target.inst_end];
        try testing.expect(mem.findScalar(ssa.Op, ops, .load64) != null);
        try testing.expect(mem.findScalar(ssa.Op, ops, .add) != null);
        if (compare) {
            var actual: [64]u64 = @splat(9);
            try testing.expectEqual(expected, try run3(a, &f, case == .unknown, &actual));
            try testing.expectEqualSlices(u64, &data, &actual);
        }
    }
}

test "LICM never speculates a disjoint load on a zero-trip path" {
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "guarded", &.{ .ptr, .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const src = try b.param(0);
    const dest = try b.param(1);
    const cond = try b.param(2);
    try b.jump(header);
    b.switchToBlock(header);
    try b.branch(cond, body, exit);
    b.switchToBlock(body);
    try b.store64(dest, try b.load64(src, 0), 0);
    try b.jump(header);
    b.switchToBlock(exit);
    try b.ret(cond);
    var f = try b.finish();
    defer f.deinit(a);
    f.param_noalias_mask = 2;
    try testing.expect(!try runLicm(a, &f));
    try ssa.validateFunc(a, &f, null);
}

test "LICM hoists invariant float math and in-bounds local stack loads from guarded body" {
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "float_stack", &.{ .f64, .u64 }, .f64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const n = try b.param(1);
    const slot = try b.stackAlloc(8, 8);
    try b.store64(slot, try b.constU64(3), 0);
    try b.declareVar(1, .f64);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, x);
    try b.jump(header);
    b.switchToBlock(header);
    const i = try b.readVar(0, header);
    const acc = try b.readVar(1, header);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
    b.switchToBlock(body);
    const scale_i = try b.load64(slot, 0);
    const scale_f = try b.convertFloat(scale_i, .f64, false);
    const inv = try b.fadd(scale_f, x);
    try b.writeVar(1, body, try b.fadd(acc, inv));
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(header);
    b.switchToBlock(exit);
    try b.ret(acc);
    var f = try b.finish();
    defer f.deinit(a);
    try testing.expect(try runLicm(a, &f));
    try ssa.validateFunc(a, &f, null);
    const pre = f.blocks.items[entry];
    const pre_ops = f.insts.items(.op)[pre.inst_start..pre.inst_end];
    try testing.expect(mem.findScalar(ssa.Op, pre_ops, .load64) != null);
    try testing.expect(mem.findScalar(ssa.Op, pre_ops, .u64_to_f64) != null);
    try testing.expect(mem.findScalar(ssa.Op, pre_ops, .fadd) != null);
}

test "LICM leaves what is known behind a branch behind it" {
    const a = testing.allocator;
    for ([_]bool{ false, true }) |always| {
        var b = try ssa.SsaBuilder.init(a, "known", &.{ .u64, .u64, .ptr }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const latch = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const dest = try b.param(2);
        try b.jump(header);
        b.switchToBlock(header);
        const early = if (always) try b.know(p, .{ .nonzero = true }) else p;
        try b.branch(p, body, latch);
        b.switchToBlock(body);
        try b.store64(dest, if (always) early else try b.know(p, .{ .nonzero = true }), 0);
        try b.jump(latch);
        b.switchToBlock(latch);
        try b.branch(try b.load64(dest, 8), header, exit);
        b.switchToBlock(exit);
        try b.ret(p);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try runLicm(a, &f);
        try ssa.validateFunc(a, &f, null);
        const at = mem.findScalar(ssa.Op, f.insts.items(.op), .copy).?;
        try testing.expectEqual(always, at < f.blocks.items[entry].inst_end);
    }
}

test "LICM hoists disjoint struct fields across unknown bases, borrows, calls, and heap, with negative soundness controls" {
    const a = testing.allocator;
    // 1. Struct { ptr: 0, len: 8, sum: 16 } accessed via &mut State (Borrow) in a guarded loop:
    // both `len` (header) and `ptr` (guarded body) hoist while `sum` is updated in memory,
    // and dereferencing `ptr` (loaded pointer) in the guarded body does NOT speculatively hoist!
    {
        var b = try ssa.SsaBuilder.init(a, "struct_loop", &.{.ptr}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const state = try b.param(0);
        b.insts.items(.rhs)[state] = @bitCast(ssa.Borrow{
            .input = 0,
            .exclusive = true,
            .alignment = 8,
            .bytes = 24,
        });
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        try b.writeVar(0, entry, zero);
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const len = try b.load64(state, 8);
        try b.branch(try b.cmp(.cmp_ult, i, len), body, exit);
        b.switchToBlock(body);
        const ptr = try b.load64(state, 0);
        const first_elem = try b.load64(ptr, 0);
        const elem = try b.load64(try b.gep(ptr, i, 8), 0);
        const cur = try b.load64(state, 16);
        try b.store64(state, try b.add(cur, try b.add(elem, first_elem)), 16);
        try b.writeVar(0, body, try b.add(i, one));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(try b.load64(state, 16));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        f.param_noalias_mask = 1;

        var orig = try f.clone(a);
        defer orig.deinit(a);

        try testing.expect(try runLicm(a, &f));
        try ssa.validateFunc(a, &f, null);

        // Entry now holds both hoisted loads (`len` and `ptr`).
        const pre = f.blocks.items[entry];
        try testing.expectEqual(2, mem.countScalar(ssa.Op, f.insts.items(.op)[pre.inst_start..pre.inst_end], .load64));
        // Header no longer loads `len`.
        const hdr = f.blocks.items[header];
        try testing.expectEqual(0, mem.countScalar(ssa.Op, f.insts.items(.op)[hdr.inst_start..hdr.inst_end], .load64));
        // Body still holds `first_elem`, `elem`, and `cur` (loaded `ptr` must NOT be speculatively dereferenced!).
        const bdy = f.blocks.items[body];
        try testing.expectEqual(3, mem.countScalar(ssa.Op, f.insts.items(.op)[bdy.inst_start..bdy.inst_end], .load64));

        // Differential interpreter check: both 0-trip (with null `ptr`!) and 4-trip executions match!
        for ([_]u64{ 0, 4 }) |n| {
            var m0: ssa.Module = .{};
            defer m0.deinit(a);
            _ = try m0.addFunction(a, try orig.clone(a));
            var m1: ssa.Module = .{};
            defer m1.deinit(a);
            _ = try m1.addFunction(a, try f.clone(a));
            var interp0 = ssa.Interp.init(a, &m0, .{});
            var interp1 = ssa.Interp.init(a, &m1, .{});
            const s0 = try interp0.allocate(24, 8);
            const s1 = try interp1.allocate(24, 8);
            if (n != 0) {
                const buf0 = try interp0.allocate(32, 8);
                const buf1 = try interp1.allocate(32, 8);
                for (0..4) |k| {
                    const v: u64 = 10 + k * 7;
                    try interp0.store(.{ .slot = buf0 }, @intCast(k * 8), 8, .{ .word = v });
                    try interp1.store(.{ .slot = buf1 }, @intCast(k * 8), 8, .{ .word = v });
                }
                try interp0.store(.{ .slot = s0 }, 0, 8, .{ .slot = buf0 });
                try interp1.store(.{ .slot = s1 }, 0, 8, .{ .slot = buf1 });
            } else {
                // Null `ptr` with `len == 0`: speculative dereference of `ptr` would fault!
                try interp0.store(.{ .slot = s0 }, 0, 8, .{ .word = 0 });
                try interp1.store(.{ .slot = s1 }, 0, 8, .{ .word = 0 });
            }
            try interp0.store(.{ .slot = s0 }, 8, 8, .{ .word = n });
            try interp1.store(.{ .slot = s1 }, 8, 8, .{ .word = n });
            try interp0.store(.{ .slot = s0 }, 16, 8, .{ .word = 5 });
            try interp1.store(.{ .slot = s1 }, 16, 8, .{ .word = 5 });
            const r0 = try (try interp0.call(0, &.{.{ .slot = s0 }})).bits();
            const r1 = try (try interp1.call(0, &.{.{ .slot = s1 }})).bits();
            try testing.expectEqual(r0, r1);
            try testing.expectEqual(
                try (try interp0.load(.{ .slot = s0 }, 16, 8)).bits(),
                try (try interp1.load(.{ .slot = s1 }, 16, 8)).bits(),
            );
        }
    }

    // 2. Loaded (unknown-base) pointer struct disjoint field vs overlapping partial-width store,
    // plus negative controls: interior-mutable borrow, slice borrow, escaped stack slot, private across call.
    const Case = enum {
        loaded_disjoint,
        loaded_overlap,
        derived_stack_vs_unknown,
        escaped_stack_vs_unknown,
        interior_mutable_guarded,
        slice_borrow_guarded,
        private_across_other_call,
        private_passed_to_call,
        fresh_heap_disjoint,
    };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const malloc_sym = try m.internExternSym(a, "malloc");
        var b = try ssa.SsaBuilder.init(a, "alias_licm", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const n = try b.param(2);
        const one = try b.constU64(1);
        const loaded_s = try b.load64(p0, 0);
        const slot = try b.stackAlloc(16, 8);
        try b.store64(slot, one, 8);
        if (case == .escaped_stack_vs_unknown) try b.store64(p1, slot, 0);
        const slot_field = try b.add(slot, try b.constU64(8));
        const malloc_fn = try b.externAddr(malloc_sym);
        const heap_ptr = if (case == .fresh_heap_disjoint)
            try b.callIndirect(malloc_fn, .ptr, &.{try b.constU64(64)})
        else
            p1;
        if (case == .interior_mutable_guarded or case == .slice_borrow_guarded) {
            b.insts.items(.rhs)[p0] = @bitCast(ssa.Borrow{
                .input = 0,
                .frozen = case == .slice_borrow_guarded,
                .exclusive = false,
                .alignment = 8,
                .bytes = 24,
                .counted = case == .slice_borrow_guarded,
            });
        }
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, one);
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const acc = try b.readVar(1, header);
        const hdr_val = switch (case) {
            .loaded_disjoint, .loaded_overlap => try b.load64(loaded_s, 0),
            .private_across_other_call, .private_passed_to_call, .fresh_heap_disjoint => try b.load64(p0, 0),
            else => acc,
        };
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const body_val = switch (case) {
            .derived_stack_vs_unknown, .escaped_stack_vs_unknown => blk: {
                const v = try b.load64(slot_field, 0);
                try b.store64(loaded_s, v, 0);
                break :blk v;
            },
            .interior_mutable_guarded, .slice_borrow_guarded => try b.load64(p0, 0),
            .loaded_disjoint => blk: {
                try b.store64(loaded_s, i, 8);
                break :blk hdr_val;
            },
            .loaded_overlap => blk: {
                try b.store32(loaded_s, i, 4);
                break :blk hdr_val;
            },
            .private_across_other_call => blk: {
                _ = try b.call(0, .void, &.{p1});
                break :blk hdr_val;
            },
            .private_passed_to_call => blk: {
                _ = try b.call(0, .void, &.{p0});
                break :blk hdr_val;
            },
            .fresh_heap_disjoint => blk: {
                try b.store64(heap_ptr, i, 8);
                break :blk hdr_val;
            },
        };
        try b.writeVar(0, body, try b.add(i, one));
        try b.writeVar(1, body, try b.add(acc, body_val));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(acc);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        if (case == .private_across_other_call or case == .private_passed_to_call) f.param_noalias_mask = 1;
        if (case == .fresh_heap_disjoint) {
            for (0..f.insts.len) |k| {
                var x = f.insts.get(k);
                @import("cfg.zig").heapOrigin(&m, .allocate, (&x)[0..1]);
                f.insts.set(k, x);
            }
        }
        const should_hoist = switch (case) {
            .loaded_disjoint, .derived_stack_vs_unknown, .private_across_other_call, .fresh_heap_disjoint => true,
            .loaded_overlap,
            .escaped_stack_vs_unknown,
            .interior_mutable_guarded,
            .slice_borrow_guarded,
            .private_passed_to_call,
            => false,
        };
        const pre_before = mem.countScalar(
            ssa.Op,
            f.insts.items(.op)[f.blocks.items[entry].inst_start..f.blocks.items[entry].inst_end],
            .load64,
        );
        _ = try runLicm(a, &f);
        try ssa.validateFunc(a, &f, null);
        const pre_after = mem.countScalar(
            ssa.Op,
            f.insts.items(.op)[f.blocks.items[entry].inst_start..f.blocks.items[entry].inst_end],
            .load64,
        );
        try testing.expectEqual(should_hoist, pre_after > pre_before);
    }

    // 3. Zero-trip loop reading an escaped stack slot (no loop writes) must NOT speculatively hoist,
    // and exceeding LoopWrites.max_calls opaque calls sets the barrier cleanly.
    for ([_]enum { escaped_stack_zero_trip, opaque_call_budget }{ .escaped_stack_zero_trip, .opaque_call_budget }) |c| {
        var b = try ssa.SsaBuilder.init(a, "licm_guards", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p0 = try b.param(0);
        const n = try b.param(1);
        const one = try b.constU64(1);
        const slot = try b.stackAlloc(16, 8);
        const field = try b.add(slot, try b.constU64(8));
        try b.store64(field, one, 0);
        if (c == .escaped_stack_zero_trip) _ = try b.call(0, .void, &.{ slot, n });
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, one);
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const acc = try b.readVar(1, header);
        const hdr_v = if (c == .opaque_call_budget) try b.load64(p0, 0) else acc;
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const val = if (c == .escaped_stack_zero_trip) try b.load64(field, 0) else hdr_v;
        if (c == .opaque_call_budget) {
            for (0..memory_ssa.LoopWrites.max_calls + 1) |_| {
                _ = try b.call(0, .void, &.{n});
            }
        }
        try b.writeVar(0, body, try b.add(i, one));
        try b.writeVar(1, body, try b.add(acc, val));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(acc);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        if (c == .opaque_call_budget) f.param_noalias_mask = 1;
        const pre_before = mem.countScalar(
            ssa.Op,
            f.insts.items(.op)[f.blocks.items[entry].inst_start..f.blocks.items[entry].inst_end],
            .load64,
        );
        _ = try runLicm(a, &f);
        try ssa.validateFunc(a, &f, null);
        const pre_after = mem.countScalar(
            ssa.Op,
            f.insts.items(.op)[f.blocks.items[entry].inst_start..f.blocks.items[entry].inst_end],
            .load64,
        );
        try testing.expectEqual(pre_before, pre_after);
    }
}

test "licm does not hoist a potentially faulting load past earlier memchr or peek128" {
    const a = testing.allocator;
    inline for ([_]enum { memchr, peek128 }{ .memchr, .peek128 }) |kind| {
        var b = try ssa.SsaBuilder.init(a, "licm_fault_barrier", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const wp = try b.param(1);
        const n = try b.param(2);
        const q = try b.reinterpret(try b.load64(wp, 0), .ptr);
        const one = try b.constU64(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const acc = try b.readVar(1, header);
        const probed = switch (kind) {
            .memchr => try b.memchr(p, one, n),
            .peek128 => blk: {
                const v = try b.peek128(p, 0);
                break :blk try b.v128(.vmask_u8x16, v, ssa.NONE);
            },
        };
        const val = try b.load64(q, 0);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        try b.store64(q, val, 8);
        try b.writeVar(0, body, try b.add(i, one));
        try b.writeVar(1, body, try b.add(acc, try b.add(probed, val)));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(acc);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        const pre_before = mem.countScalar(
            ssa.Op,
            f.insts.items(.op)[f.blocks.items[entry].inst_start..f.blocks.items[entry].inst_end],
            .load64,
        );
        _ = try runLicm(a, &f);
        try ssa.validateFunc(a, &f, null);
        const pre_after = mem.countScalar(
            ssa.Op,
            f.insts.items(.op)[f.blocks.items[entry].inst_start..f.blocks.items[entry].inst_end],
            .load64,
        );
        try testing.expectEqual(pre_before, pre_after);
    }
}

test "LICM hoists scoped frozen borrows and peeled loop-local borrows with speculation safety controls" {
    const a = testing.allocator;
    const Case = enum {
        scoped_frozen_direct,
        scoped_frozen_phi_store,
        scoped_frozen_nested_in_body,
        scoped_frozen_after_fresh_slot,
        stack_slot_with_body_borrow,
        neg_escaped_scoped_with_aliasing_store,
        neg_scoped_after_call,
        neg_scoped_after_unknown_store,
        neg_scoped_interior_mutable,
        neg_scoped_slice_counted,
        neg_scoped_oob_bytes,
        neg_body_known_copy,
        neg_body_exclusive_borrow,
        neg_body_narrower_borrow,
        neg_scoped_reinterpret,
    };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        var b = try ssa.SsaBuilder.init(a, "scoped_licm", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const pre = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const q = try b.param(1);
        const n = try b.param(2);
        const one = try b.constU64(1);
        const zero = try b.constU64(0);
        const slot = try b.stackAlloc(8, 8);
        try b.store64(slot, try b.constU64(42), 0);
        const pivot_borrow = try b.know(p, .{});
        b.insts.items(.rhs)[pivot_borrow] = @bitCast(ssa.Borrow{
            .input = 0,
            .frozen = case != .neg_scoped_interior_mutable,
            .exclusive = false,
            .alignment = 8,
            .bytes = if (case == .neg_scoped_oob_bytes) 4 else 8,
            .counted = case == .neg_scoped_slice_counted,
        });
        b.insts.items(.aux)[pivot_borrow] = 1;
        // Same-scope exclusive slice borrow (e.g. partition(v: &mut [T], pivot: &T)) except in the
        // escaped-pointer negative case where the caller loop mutates through an unguarded alias.
        const slice_borrow = if (case == .neg_escaped_scoped_with_aliasing_store) q else blk: {
            const sb = try b.know(q, .{});
            b.insts.items(.rhs)[sb] = @bitCast(ssa.Borrow{
                .input = 1,
                .exclusive = true,
                .alignment = 8,
                .bytes = 0,
            });
            b.insts.items(.aux)[sb] = 1;
            break :blk sb;
        };
        const eight = try b.constU64(8);
        try b.jump(pre);

        b.switchToBlock(pre);
        if (case == .scoped_frozen_after_fresh_slot) {
            const tmp_slot = try b.stackAlloc(8, 8);
            try b.store64(tmp_slot, one, 0);
        }
        if (case == .neg_scoped_after_call) _ = try b.call(0, .void, &.{p});
        if (case == .neg_scoped_after_unknown_store) try b.store64(q, one, 0);
        try b.writeVar(0, pre, zero);
        try b.writeVar(1, pre, zero);
        try b.writeVar(2, pre, slice_borrow);
        try b.writeVar(3, pre, try b.add(slice_borrow, eight));
        try b.jump(header);

        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const acc = try b.readVar(1, header);
        const gap_pos = try b.readVar(2, header);
        const right_ptr = try b.readVar(3, header);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);

        b.switchToBlock(body);
        const load_ptr = switch (case) {
            .scoped_frozen_direct,
            .scoped_frozen_phi_store,
            .scoped_frozen_after_fresh_slot,
            .neg_escaped_scoped_with_aliasing_store,
            .neg_scoped_after_call,
            .neg_scoped_after_unknown_store,
            .neg_scoped_interior_mutable,
            .neg_scoped_slice_counted,
            .neg_scoped_oob_bytes,
            => pivot_borrow,
            .scoped_frozen_nested_in_body => blk: {
                const inner = try b.know(pivot_borrow, .{});
                b.insts.items(.rhs)[inner] = @bitCast(ssa.Borrow{
                    .input = 1,
                    .frozen = true,
                    .alignment = 8,
                    .bytes = 8,
                });
                b.insts.items(.aux)[inner] = 2;
                break :blk inner;
            },
            .stack_slot_with_body_borrow => blk: {
                const inner = try b.know(slot, .{});
                b.insts.items(.rhs)[inner] = @bitCast(ssa.Borrow{
                    .input = 1,
                    .frozen = true,
                    .alignment = 8,
                    .bytes = 8,
                });
                b.insts.items(.aux)[inner] = 2;
                break :blk inner;
            },
            .neg_body_known_copy => try b.know(pivot_borrow, .{ .nonzero = true }),
            .neg_body_exclusive_borrow => blk: {
                const inner = try b.know(pivot_borrow, .{});
                b.insts.items(.rhs)[inner] = @bitCast(ssa.Borrow{
                    .input = 1,
                    .exclusive = true,
                    .alignment = 8,
                    .bytes = 8,
                });
                b.insts.items(.aux)[inner] = 2;
                break :blk inner;
            },
            .neg_body_narrower_borrow => blk: {
                const inner = try b.know(pivot_borrow, .{});
                b.insts.items(.rhs)[inner] = @bitCast(ssa.Borrow{
                    .input = 1,
                    .frozen = true,
                    .alignment = 8,
                    .bytes = 4,
                });
                b.insts.items(.aux)[inner] = 2;
                break :blk inner;
            },
            .neg_scoped_reinterpret => blk: {
                const as_int = try b.reinterpret(pivot_borrow, .u64);
                break :blk try b.reinterpret(as_int, .ptr);
            },
        };
        const pv = try b.load64(load_ptr, 0);
        if (case == .scoped_frozen_phi_store) {
            try b.store64(gap_pos, pv, 0);
            try b.writeVar(2, body, right_ptr);
            try b.writeVar(3, body, try b.add(right_ptr, eight));
        } else {
            try b.store64(try b.gep(slice_borrow, i, 8), pv, 0);
            try b.writeVar(2, body, gap_pos);
            try b.writeVar(3, body, right_ptr);
        }
        try b.writeVar(0, body, try b.add(i, one));
        try b.writeVar(1, body, try b.add(acc, pv));
        try b.jump(header);

        b.switchToBlock(exit);
        try b.ret(acc);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);

        const should_hoist = switch (case) {
            .scoped_frozen_direct,
            .scoped_frozen_phi_store,
            .scoped_frozen_nested_in_body,
            .scoped_frozen_after_fresh_slot,
            .stack_slot_with_body_borrow,
            => true,
            else => false,
        };
        _ = try runLicm(a, &f);
        try ssa.validateFunc(a, &f, null);
        const pre_blk = f.blocks.items[pre];
        const pre_loads = mem.countScalar(ssa.Op, f.insts.items(.op)[pre_blk.inst_start..pre_blk.inst_end], .load64);
        const body_blk = f.blocks.items[body];
        const body_loads = mem.countScalar(ssa.Op, f.insts.items(.op)[body_blk.inst_start..body_blk.inst_end], .load64);
        try testing.expectEqual(@as(usize, if (should_hoist) 1 else 0), pre_loads);
        try testing.expectEqual(@as(usize, if (should_hoist) 0 else 1), body_loads);

        if (case != .neg_scoped_after_call) {
            for ([_]u64{ 0, 4 }) |trips| {
                const data: [64]u64 = @splat(17);
                var m0: ssa.Module = .{};
                defer m0.deinit(a);
                _ = try m0.addFunction(a, try orig.clone(a));
                var m1: ssa.Module = .{};
                defer m1.deinit(a);
                _ = try m1.addFunction(a, try f.clone(a));
                var interp0 = ssa.Interp.init(a, &m0, .{});
                var interp1 = ssa.Interp.init(a, &m1, .{});
                const o0 = try interp0.allocate(@sizeOf(@TypeOf(data)), 8);
                const o1 = try interp1.allocate(@sizeOf(@TypeOf(data)), 8);
                for (data, 0..) |w, k| {
                    try interp0.store(.{ .slot = o0 }, @intCast(8 * k), 8, .{ .word = w });
                    try interp1.store(.{ .slot = o1 }, @intCast(8 * k), 8, .{ .word = w });
                }
                var q0 = o0;
                var q1 = o1;
                q0.off += 64;
                q1.off += 64;
                const r0 = try (try interp0.call(0, &.{ .{ .slot = o0 }, .{ .slot = q0 }, .{ .word = trips } })).bits();
                const r1 = try (try interp1.call(0, &.{ .{ .slot = o1 }, .{ .slot = q1 }, .{ .word = trips } })).bits();
                try testing.expectEqual(r0, r1);
            }
        }
    }
}

test "LICM keeps loop-local Borrow copies inside outer loop while hoisting inner scoped loads" {
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "nested_scoped_licm", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    const outer_pre = try b.createBlock();
    const outer_h = try b.createBlock();
    const inner_pre = try b.createBlock();
    const inner_h = try b.createBlock();
    const inner_body = try b.createBlock();
    const outer_latch = try b.createBlock();
    const outer_exit = try b.createBlock();

    b.switchToBlock(outer_pre);
    const q = try b.param(0);
    const outer_n = try b.param(1);
    const inner_n = try b.param(2);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const slot = try b.stackAlloc(8, 8);
    try b.store64(slot, zero, 0);
    try b.writeVar(0, outer_pre, zero); // outer_i
    try b.writeVar(1, outer_pre, zero); // acc
    try b.jump(outer_h);

    b.switchToBlock(outer_h);
    const outer_i = try b.readVar(0, outer_h);
    const acc0 = try b.readVar(1, outer_h);
    // Scoped Borrow copy in outer mandatory header: models an inlined call executed once per outer iteration.
    const scoped = try b.know(slot, .{});
    b.insts.items(.rhs)[scoped] = @bitCast(ssa.Borrow{
        .input = 0,
        .frozen = true,
        .alignment = 8,
        .bytes = 8,
    });
    b.insts.items(.aux)[scoped] = 1;
    const q_scoped = try b.know(q, .{});
    b.insts.items(.rhs)[q_scoped] = @bitCast(ssa.Borrow{
        .input = 1,
        .exclusive = true,
        .alignment = 8,
        .bytes = 0,
    });
    b.insts.items(.aux)[q_scoped] = 1;
    try b.branch(try b.cmp(.cmp_ult, outer_i, outer_n), inner_pre, outer_exit);

    b.switchToBlock(inner_pre);
    try b.writeVar(2, inner_pre, zero); // j
    try b.writeVar(3, inner_pre, acc0); // inner_acc
    try b.jump(inner_h);

    b.switchToBlock(inner_h);
    const j = try b.readVar(2, inner_h);
    const inner_acc = try b.readVar(3, inner_h);
    try b.branch(try b.cmp(.cmp_ult, j, inner_n), inner_body, outer_latch);

    b.switchToBlock(inner_body);
    const val = try b.load64(scoped, 0);
    try b.store64(try b.gep(q_scoped, j, 8), val, 0);
    try b.writeVar(2, inner_body, try b.add(j, one));
    try b.writeVar(3, inner_body, try b.add(inner_acc, val));
    try b.jump(inner_h);

    b.switchToBlock(outer_latch);
    const next_i = try b.add(outer_i, one);
    // Mutates `slot` after the inlined borrow's scope ends in this outer iteration.
    try b.store64(slot, next_i, 0);
    try b.writeVar(0, outer_latch, next_i);
    try b.writeVar(1, outer_latch, inner_acc);
    try b.jump(outer_h);

    b.switchToBlock(outer_exit);
    try b.ret(acc0);
    for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));

    var f = try b.finish();
    defer f.deinit(a);
    var orig = try f.clone(a);
    defer orig.deinit(a);

    _ = try runLicm(a, &f);
    try ssa.validateFunc(a, &f, null);

    // The load must hoist to inner_pre (out of inner_body), but MUST NOT hoist to outer_pre.
    const ops = f.insts.items(.op);
    const op_blk = f.blocks.items[outer_pre];
    const ip_blk = f.blocks.items[inner_pre];
    const ib_blk = f.blocks.items[inner_body];
    try testing.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, ops[op_blk.inst_start..op_blk.inst_end], .load64));
    try testing.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, ops[ip_blk.inst_start..ip_blk.inst_end], .load64));
    try testing.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, ops[ib_blk.inst_start..ib_blk.inst_end], .load64));

    var m0: ssa.Module = .{};
    defer m0.deinit(a);
    _ = try m0.addFunction(a, try orig.clone(a));
    var m1: ssa.Module = .{};
    defer m1.deinit(a);
    _ = try m1.addFunction(a, try f.clone(a));
    var interp0 = ssa.Interp.init(a, &m0, .{});
    var interp1 = ssa.Interp.init(a, &m1, .{});
    const o0 = try interp0.allocate(64, 8);
    const o1 = try interp1.allocate(64, 8);
    const r0 = try (try interp0.call(0, &.{ .{ .slot = o0 }, .{ .word = 3 }, .{ .word = 4 } })).bits();
    const r1 = try (try interp1.call(0, &.{ .{ .slot = o1 }, .{ .word = 3 }, .{ .word = 4 } })).bits();
    try testing.expectEqual(@as(u64, 12), r0);
    try testing.expectEqual(r0, r1);
}

test "LICM scopedSafeAtPre walks CFG diamonds and rejects aliasing stores on either arm" {
    const a = testing.allocator;
    for ([_]bool{ false, true }) |store_on_arm| {
        var b = try ssa.SsaBuilder.init(a, "diamond_scoped", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const arm_a = try b.createBlock();
        const arm_b = try b.createBlock();
        const pre = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();

        b.switchToBlock(entry);
        const p = try b.param(0);
        const q = try b.param(1);
        const n = try b.param(2);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const pivot = try b.know(p, .{});
        b.insts.items(.rhs)[pivot] = @bitCast(ssa.Borrow{
            .input = 0,
            .frozen = true,
            .alignment = 8,
            .bytes = 8,
        });
        b.insts.items(.aux)[pivot] = 1;
        const q_scoped = try b.know(q, .{});
        b.insts.items(.rhs)[q_scoped] = @bitCast(ssa.Borrow{
            .input = 1,
            .exclusive = true,
            .alignment = 8,
            .bytes = 0,
        });
        b.insts.items(.aux)[q_scoped] = 1;
        try b.branch(try b.cmp(.cmp_ult, one, n), arm_a, arm_b);

        b.switchToBlock(arm_a);
        const fresh = try b.stackAlloc(8, 8);
        try b.store64(fresh, one, 0);
        try b.jump(pre);

        b.switchToBlock(arm_b);
        if (store_on_arm) try b.store64(q, one, 0);
        try b.jump(pre);

        b.switchToBlock(pre);
        try b.writeVar(0, pre, zero);
        try b.writeVar(1, pre, zero);
        try b.jump(header);

        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const acc = try b.readVar(1, header);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);

        b.switchToBlock(body);
        const pv = try b.load64(pivot, 0);
        try b.store64(try b.gep(q_scoped, i, 8), pv, 0);
        try b.writeVar(0, body, try b.add(i, one));
        try b.writeVar(1, body, try b.add(acc, pv));
        try b.jump(header);

        b.switchToBlock(exit);
        try b.ret(acc);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try runLicm(a, &f);
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        const pre_blk = f.blocks.items[pre];
        const body_blk = f.blocks.items[body];
        const expected_pre: usize = if (store_on_arm) 0 else 1;
        const expected_body: usize = if (store_on_arm) 1 else 0;
        try testing.expectEqual(
            expected_pre,
            mem.countScalar(ssa.Op, ops[pre_blk.inst_start..pre_blk.inst_end], .load64),
        );
        try testing.expectEqual(
            expected_body,
            mem.countScalar(ssa.Op, ops[body_blk.inst_start..body_blk.inst_end], .load64),
        );
    }
}
