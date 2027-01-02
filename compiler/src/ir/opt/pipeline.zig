//! The passes over one function, in their order.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ssa/mod.zig");
const Function = ssa.Function;
const Trace = @import("../explain.zig").Trace;
const cfg = @import("cfg.zig");
const licm = @import("licm.zig");
const sroa = @import("sroa.zig");
const optimizePass = @import("pass.zig").optimizePass;
const optimizePassWithProfile = @import("pass.zig").optimizePassWithProfile;
const runs = @import("../passes.zig").runs;
const Before = @import("honest.zig").Before;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const fast_math = @import("fast_math.zig");

pub const OptLevel = enum { dev, release };

pub const OptStats = struct {
    folded: u32 = 0,
    cse_hits: u32 = 0,
    strength_reduced: u32 = 0,
    dce_removed: u32 = 0,
    blocks_reordered: u32 = 0,

    pub fn merge(total: *OptStats, s: OptStats) void {
        inline for (comptime std.meta.fieldNames(OptStats)) |name| @field(total, name) += @field(s, name);
    }
};

/// Without its module: nothing is known of what it calls.
pub fn optimizeFunc(allocator: Allocator, func: *Function) !OptStats {
    return alone(.release, allocator, func);
}

/// For a code generator that may not take vectors as values.
pub fn optimizeFuncFor(allocator: Allocator, func: *Function, vectors: bool) !OptStats {
    var scratch: ssa.jobs.Scratch = undefined;
    scratch.init(allocator);
    defer scratch.deinit();
    return optimize(.release, allocator, func, &scratch, &.{}, .{ .vectors = vectors }, null);
}

/// One pass and no loops.
pub fn optimizeFuncDev(allocator: Allocator, func: *Function) !OptStats {
    return alone(.dev, allocator, func);
}

/// Fast, purely function-local optimization for `--opt build` cache misses: drops borrow/known copy wrappers, runs
/// one linear O(N) dev scalar/store-forward/DCE pass, promotes multi-block non-escaping stack fields via pruned
/// `mem2reg` plus `cfg.simplify`, and runs one cleanup dev pass when promotion or CFG simplification changes the IR.
pub fn optimizeBuildFunc(allocator: Allocator, func: *Function, backing: Allocator, trace: ?*Trace) !void {
    if (func.insts.len == 0 or func.blocks.items.len == 0) return;
    var pass_arena = std.heap.ArenaAllocator.init(backing);
    defer pass_arena.deinit();
    const pass_a = pass_arena.allocator();
    const forgot = forget(func, .everything);
    if (trace) |t| if (forgot) try t.record(func, "forget");
    _ = try optimizePass(.dev, allocator, func, pass_a, &.{}, false, trace);
    _ = pass_arena.reset(.retain_capacity);
    const promoted = runs(.slots) and try sroa.runMem2Reg(allocator, func, pass_a, trace);
    const simplified = try cfg.simplify(allocator, func, pass_a, trace);
    if (promoted or simplified) {
        _ = pass_arena.reset(.retain_capacity);
        _ = try optimizePass(.dev, allocator, func, pass_a, &.{}, false, trace);
    }
}

fn alone(comptime level: OptLevel, allocator: Allocator, func: *Function) !OptStats {
    var scratch: ssa.jobs.Scratch = undefined;
    scratch.init(allocator);
    defer scratch.deinit();
    return optimize(level, allocator, func, &scratch, &.{}, .{}, null);
}

/// Scalar code only, in the order it was written, for a target without the vectors and the layout of a CPU.
pub fn optimizeScalar(allocator: Allocator, func: *Function, scratch: Allocator) !void {
    _ = try optimizePass(.release, allocator, func, scratch, &.{}, false, null);
    const simplified = try cfg.simplify(allocator, func, scratch, null);
    const promoted = try sroa.runTracked(allocator, func, scratch, null);
    if (simplified or promoted) _ = try optimizePass(.release, allocator, func, scratch, &.{}, false, null);
}

/// Makes `func` small. Its columns are borrowed, so only the copy that `output` gets takes their place.
pub fn compact(output: Allocator, func: *Function, scratch: Allocator, trace: ?*Trace) !void {
    var copy = try func.clone(scratch);
    _ = try optimizePass(.release, scratch, &copy, scratch, &.{}, false, trace);
    const changed = try cfg.simplify(scratch, &copy, scratch, trace);
    if (changed) _ = try optimizePass(.dev, scratch, &copy, scratch, &.{}, false, trace);
    func.* = try copy.clone(output);
}

pub const To = struct {
    /// Put cold blocks last.
    layout: bool = true,
    /// Nothing looks at a division after this, so it may become what is cheaper.
    last: bool = true,
    /// The code generator takes vectors as values.
    vectors: bool = true,
    /// An earlier round left the function as it is, and only its loops have to be looked at.
    settled: bool = false,
    /// Where the read-only data is that the function points at.
    module: ?*const ssa.Module = null,
    /// Optional per-callee sample counts for profile-guided basic-block layout.
    callee_counts: []const u64 = &.{},
};

pub fn optimize(
    comptime level: OptLevel,
    allocator: Allocator,
    func: *Function,
    scratch: *ssa.jobs.Scratch,
    callees: ssa.CalleeFacts,
    to: To,
    trace: ?*Trace,
) !OptStats {
    if (level == .dev) return optimizePassWithProfile(
        .dev,
        allocator,
        func,
        scratch.allocator(),
        callees,
        to.module,
        to.callee_counts,
        to.layout,
        trace,
    );
    if (func.insts.len == 0 or func.blocks.items.len == 0) return .{};
    var passes: Passes = .{
        .allocator = allocator,
        .func = func,
        .scratch = scratch,
        .callees = callees,
        .callee_counts = to.callee_counts,
        .module = to.module,
        .layout = to.layout,
        .vectors = to.vectors,
        .trace = trace,
    };
    if (!to.settled) {
        try passes.straighten();
        _ = try passes.short();
        try passes.narrow(6);
        if (try passes.short()) try passes.narrow(5);
        if (try passes.select(.idle_only)) try passes.narrow(5);
    }
    // All is as the earlier round left it, but for the loops.
    if (to.settled) {
        if (to.last and try passes.select(.cheap_alu)) try passes.narrow(2);
        try passes.wide();
        return passes.stats;
    }
    // Nothing makes more of these after this, and nobody has to look at the copies again.
    if (to.last and try passes.once()) try passes.narrow(2);
    const cheaper = to.last and try passes.divisions();
    if (cheaper) {
        // A way that got its own copy of a block may have read the same word before, and says more of what follows it.
        try passes.scalar();
        if (try passes.loads()) try passes.scalar();
        _ = try passes.divisions();
    }
    passes.begin();
    const moved = runs(.hoisting) and
        try licm.runLicmWithModule(allocator, func, scratch.allocator(), callees, to.module);
    try passes.done("licm", moved);
    passes.begin();
    const told = to.last and forget(func, .everything);
    try passes.before.check(func, "forget", told);
    if (told) passes.invalidateSettled();
    if (moved or cheaper or told) try passes.scalar();
    // Inlined pointer arguments carry borrow copies until `forget` drops them, hiding aligned and local slots from
    // SROA.
    if (told and passes.hasSlots() and try passes.slots()) try passes.scalar();
    // A block that names a borrow is never copied. Now none does, so a way that knows its branch may go past it.
    if (told) try passes.narrow(3) else if (moved and try passes.loads()) try passes.scalar();
    // Unswitch compact loops on hoisted invariant branches before late short-loop unrolling, IVSR, and vectorization.
    if (to.last and try passes.unswitch()) try passes.narrow(2);
    // Late short-loop unrolling catches loops whose trip bound or body size settled after `narrow` / `unswitch`.
    if (to.last and try passes.short()) try passes.narrow(2);
    // Flatten pure ALU diamonds after borrow removal, jump threading, and unswitching, before IVSR and vectorization.
    if (to.last and try passes.select(.cheap_alu)) try passes.narrow(2);
    // Strength-reduce counted-loop `mul(iv, stride)` into additive PHIs before vectorization / 4x unrolling.
    if (to.last and try passes.ivsr()) try passes.narrow(2);
    // Only now do the call and all reads name the same pointer without borrow copies.
    if (to.last and runs(.temporary)) {
        if (to.module) |m| {
            passes.begin();
            const borrowed = try @import("temporary.zig").run(scratch.allocator(), m, func);
            try passes.done("temporary", borrowed);
            if (borrowed) {
                try passes.scalar();
                if (try passes.blocks()) try passes.scalar();
                try passes.narrow(2);
            }
        }
    }
    if (to.last) try passes.wide();
    return passes.stats;
}

/// A phi that gets another name of a constant gets the constant, which needs no register of its own on the way.
pub fn unname(f: *Function, scratch: Allocator) !void {
    const ops = f.insts.items(.op);
    for (ops, 0..) |op, phi| {
        if (op == .phi) {
            for (f.phi_incomings.items[f.insts.items(.lhs)[phi]..][0..f.insts.items(.rhs)[phi]]) |*arg| {
                const v = f.original(arg.value);
                if (ops[v] == .const_u64) arg.value = v;
            }
        }
    }
    // Dead code went before this. A name that nobody reads would still be written to a register.
    var read = try Bitset.init(scratch, f.insts.len);
    defer read.deinit(scratch);
    for (0..ops.len) |user| {
        var inputs = f.operands(user);
        while (inputs.next()) |input| if (input.value < ops.len) read.set(input.value);
    }
    for (ops, 0..) |op, i| if (op == .copy and !read.get(i)) f.insts.set(i, .{ .op = .nop, .ty = .void });
}

/// Nobody asks any more what the front end knew of a word, so the copies that say it have no readers. At the very end
/// nobody asks either which accesses go through one borrow.
pub fn forget(f: *Function, what: enum { words, everything }) bool {
    const ops = f.insts.items(.op);
    const values = f.insts.items(.lhs);
    var any = false;
    for (0..ops.len) |i| any = any or says(f.insts.get(i), what == .everything);
    if (!any) return false;
    for (0..ops.len) |user| {
        var inputs = f.operands(user);
        while (inputs.next()) |input| {
            var v = input.value;
            while (v < ops.len and says(f.insts.get(v), what == .everything)) v = values[v];
            if (v != input.value) input.set(f, @intCast(user), v);
        }
    }
    return true;
}

/// Whether `f` still carries any scoped borrow `copy` instructions dropped by `forget(f, .everything)`.
pub fn hasBorrows(f: *const Function) bool {
    for (0..f.insts.len) |i| {
        const x = f.insts.get(i);
        if (x.op == .copy and ssa.Borrow.decode(x) != null) return true;
    }
    return false;
}

fn says(x: ssa.Inst, borrows: bool) bool {
    return x.op == .copy and (ssa.Known.decode(x) != null or borrows and ssa.Borrow.decode(x) != null);
}

const Passes = struct {
    allocator: Allocator,
    func: *Function,
    scratch: *ssa.jobs.Scratch,
    callees: ssa.CalleeFacts,
    callee_counts: []const u64 = &.{},
    module: ?*const ssa.Module,
    layout: bool,
    vectors: bool,
    trace: ?*Trace,
    stats: OptStats = .{},
    before: Before = undefined,
    /// True once `short_loops.run` returned `false` on the current unmodified IR.
    short_settled: bool = false,
    /// True once `flow.run(..., false)` returned `false` on the current unmodified IR.
    flow_settled: bool = false,

    fn invalidateSettled(p: *Passes) void {
        p.short_settled = false;
        p.flow_settled = false;
    }

    fn begin(p: *Passes) void {
        p.before = .of(p.func);
    }

    /// `changed` is what the pass says of itself. The worker's memory is free again.
    fn done(p: *Passes, name: []const u8, changed: bool) !void {
        try p.before.check(p.func, name, changed);
        if (changed) p.invalidateSettled();
        if (p.trace) |t| try t.record(p.func, name);
        p.scratch.reset();
    }

    fn scalar(p: *Passes) !void {
        p.invalidateSettled();
        p.stats.merge(try optimizePassWithProfile(
            .release,
            p.allocator,
            p.func,
            p.scratch.allocator(),
            p.callees,
            p.module,
            p.callee_counts,
            p.layout,
            p.trace,
        ));
        p.scratch.reset();
    }

    fn blocks(p: *Passes) !bool {
        defer p.scratch.reset();
        p.begin();
        const joined = runs(.joins) and try @import("joins.zig").run(p.allocator, p.func, p.scratch.allocator());
        const changed = try cfg.simplify(p.allocator, p.func, p.scratch.allocator(), p.trace);
        try p.before.check(p.func, "cfg", joined or changed);
        if (joined or changed) p.invalidateSettled();
        return joined or changed;
    }

    fn slots(p: *Passes) !bool {
        defer p.scratch.reset();
        if (!runs(.slots)) return false;
        p.begin();
        const lent = runs(.lent) and try @import("lent.zig").run(p.allocator, p.func, p.callees, p.scratch.allocator());
        try p.done("lent", lent);
        p.begin();
        const kept = runs(.loop_fields) and
            try @import("loop_fields.zig").run(p.allocator, p.func, p.callees, p.module, p.scratch.allocator());
        try p.done("loop_fields", kept);
        p.begin();
        const changed = try sroa.runTracked(p.allocator, p.func, p.scratch.allocator(), p.trace);
        try p.done("sroa", changed);
        // A slot of this round, or a body that was just inlined, may hold what a value of an earlier one does.
        p.begin();
        const joined = runs(.twins) and try @import("twins.zig").run(p.func, p.scratch.allocator());
        try p.done("twins", joined);
        return lent or kept or changed or joined;
    }

    fn hasSlots(p: *const Passes) bool {
        return std.mem.findScalar(ssa.Op, p.func.insts.items(.op), .stack_alloc) != null;
    }

    /// Values, blocks and stack slots for the first time.
    fn straighten(p: *Passes) !void {
        p.begin();
        const searched = !p.vectors and runs(.whole_search) and @import("whole_search.zig").run(p.func);
        try p.done("whole_search", searched);
        if (p.func.insts.len > 32768) {
            p.stats.merge(try optimizePass(
                .dev,
                p.allocator,
                p.func,
                p.scratch.allocator(),
                p.callees,
                false,
                p.trace,
            ));
            p.scratch.reset();
        }
        try p.scalar();
        _ = try p.diamonds(.idle_only);
        const joined = try p.blocks();
        // Seven shift/OR pairs plus a block and terminator need at least
        // 16 ops. Smaller bodies can only benefit from stack forwarding.
        const candidate = p.func.insts.len >= 16 or
            (p.func.param_noalias_mask != 0 and p.func.blocks.items.len > 1) or
            p.hasSlots();
        const promoted = candidate and try p.slots();
        if (!joined and !promoted) return;
        try p.scalar();
        // Forwarded loads and pruned phis can make a second branch constant.
        // Remove its dead edge before computing natural loops.
        _ = try p.blocks();
    }

    /// Loops of a few turns, from the inside out.
    fn short(p: *Passes) !bool {
        if (!runs(.short_loops)) return false;
        if (p.trace == null and p.short_settled) return false;
        var any = false;
        for (0..3) |_| {
            p.begin();
            const changed = try @import("short_loops.zig").run(p.allocator, p.func, p.module, p.scratch.allocator());
            try p.done("short_loops", changed);
            if (!changed) {
                p.short_settled = true;
                break;
            }
            any = true;
            try p.scalar();
            _ = try p.blocks();
            if (p.hasSlots() and try p.slots()) {
                try p.scalar();
                _ = try p.blocks();
            }
        }
        return any;
    }

    /// Unswitches compact loops on hoisted loop-invariant branches, simplifying dead arms between rounds.
    fn unswitch(p: *Passes) !bool {
        if (!runs(.loop_unswitch)) return false;
        var any = false;
        for (0..3) |_| {
            p.begin();
            const changed = try @import("loop_unswitch.zig").run(p.allocator, p.func, p.scratch.allocator());
            try p.done("loop_unswitch", changed);
            if (!changed) break;
            any = true;
            try p.scalar();
            _ = try p.blocks();
        }
        return any;
    }

    /// Strength-reduces counted-loop `mul(iv, stride)` into additive loop-carried PHIs.
    fn ivsr(p: *Passes) !bool {
        if (!runs(.ivsr)) return false;
        p.begin();
        const changed = try @import("ivsr.zig").run(p.allocator, p.func, p.scratch.allocator());
        try p.done("ivsr", changed);
        if (!changed) return false;
        try p.scalar();
        _ = try p.blocks();
        return true;
    }

    fn once(p: *Passes) !bool {
        p.begin();
        const joined = runs(.one_test) and
            try @import("one_test.zig").run(p.allocator, p.func, p.callees, p.scratch.allocator());
        try p.done("one_test", joined);
        if (!joined) return false;
        try p.scalar();
        if (try p.blocks()) try p.scalar();
        return true;
    }

    /// What holds at each place decides comparisons and branches, which makes more hold.
    fn narrow(p: *Passes, limit: usize) !void {
        if (try p.loads()) try p.scalar();
        if (!runs(.facts)) return;
        var moved = false;
        for (0..limit) |_| {
            p.begin();
            const changed = try @import("flow.zig").run(p.allocator, p.func, p.scratch.allocator(), false);
            try p.done("flow", changed);
            if (!changed) {
                p.flow_settled = true;
                // Ways that no longer meet leave one load above the other, and then the same tests of both words.
                if (!moved or !try p.loads()) return;
                moved = false;
                try p.scalar();
                continue;
            }
            moved = true;
            try p.scalar();
            if (!try p.blocks()) continue;
            if (p.hasSlots()) _ = try p.slots();
            try p.scalar();
            // A phi with one way in is a copy now, which would be a move of its own in front of the next phi.
            if (try p.blocks()) try p.scalar();
        }
    }

    fn loads(p: *Passes) !bool {
        p.begin();
        const known = runs(.loads) and
            try @import("loads.zig").run(p.allocator, p.func, p.callees, p.module, p.scratch.allocator());
        try p.done("loads", known);
        p.begin();
        const lanes = if (p.module) |m|
            runs(.first_lanes) and try @import("first_lane.zig").run(p.allocator, p.func, m, p.scratch.allocator())
        else
            false;
        try p.done("first_lane", lanes);
        return known or lanes;
    }

    fn diamonds(p: *Passes, mode: fast_math.DiamondMode) !bool {
        p.begin();
        const found = runs(.diamonds) and try fast_math.selectDiamondsWith(p.allocator, p.func, mode);
        try p.done("fast_math", found);
        return found;
    }

    fn select(p: *Passes, mode: fast_math.DiamondMode) !bool {
        if (!try p.diamonds(mode)) return false;
        _ = try p.blocks();
        try p.scalar();
        return true;
    }

    /// A loop is changed once, when nothing moves into it or out of it any more. All other passes see it as it is
    /// written, and none of them has to look at the blocks that come before it here.
    fn wide(p: *Passes) !void {
        if (!p.vectors) return;
        p.begin();
        const pre_joined = runs(.halves) and try @import("halves.zig").join(p.allocator, p.func, p.scratch.allocator());
        try p.done("halves", pre_joined);
        if (pre_joined) try p.scalar();
        p.begin();
        const laned = try @import("loop_lanes.zig").runWithFacts(p.allocator, p.func, p.callees, p.scratch.allocator());
        try p.done("loop_lanes", laned);
        // Native targets (`p.vectors`) unroll small remaining scalar loops 4x after vectorization.
        p.begin();
        const unrolled = runs(.loop_lanes) and
            try @import("loop_unroll.zig").run(p.allocator, p.func, p.scratch.allocator());
        try p.done("loop_unroll", unrolled);
        p.begin();
        const slped = runs(.slp) and
            try @import("slp.zig").run(p.allocator, p.func, p.scratch.allocator());
        try p.done("slp", slped);
        if (!laned and !unrolled and !slped) return;
        if (laned or slped) {
            // A pair made inside the loop can feed a scalar sum on the way out.
            p.begin();
            const joined = runs(.halves) and try @import("halves.zig").join(p.allocator, p.func, p.scratch.allocator());
            try p.done("halves", joined);
        }
        // The new blocks have their constants inside.
        p.begin();
        const moved = runs(.hoisting) and
            try licm.runLicmWithModule(p.allocator, p.func, p.scratch.allocator(), p.callees, p.module);
        try p.done("licm", moved);
        try p.scalar();
        // Constant-trip vectorized inner loops collapse to straight-line fixed-offset vector accesses;
        // simplify dead tails via `narrow` and promote newly-exposed local vector slots into enclosing loop phis.
        if (laned) {
            if (try p.blocks()) try p.scalar();
            try p.narrow(2);
            if (p.hasSlots() and try p.slots()) {
                try p.scalar();
                if (try p.blocks()) try p.scalar();
            }
        }
        // Unrolling exposes same-base disjoint offsets across iterations; forward redundant loads once.
        if (unrolled and try p.loads()) try p.scalar();
    }

    fn hasCycle(f: *const Function, scratch: Allocator) !bool {
        const nb = f.blocks.items.len;
        if (nb <= 1) return false;
        const Frame = struct { b: ssa.BlockId, edge: u8 };
        const color = try scratch.alloc(u8, nb);
        defer scratch.free(color);
        @memset(color, 0);
        const stack = try scratch.alloc(Frame, nb);
        defer scratch.free(stack);
        color[0] = 1;
        stack[0] = .{ .b = 0, .edge = 0 };
        var sp: usize = 1;
        while (sp != 0) {
            const top = &stack[sp - 1];
            const edges = f.terminator(top.b).edges();
            if (top.edge >= edges.len) {
                color[top.b] = 2;
                sp -= 1;
                continue;
            }
            const next = edges[top.edge];
            top.edge += 1;
            if (next == ssa.NONE or next >= nb) continue;
            if (color[next] == 1) return true;
            if (color[next] == 0) {
                color[next] = 1;
                stack[sp] = .{ .b = next, .edge = 0 };
                sp += 1;
            }
        }
        return false;
    }

    fn needsLateFlow(p: *Passes) !bool {
        if (p.trace != null) return true;
        if (p.func.insts.len > @import("cost.zig").flow_insts) return false;
        if (!p.flow_settled) return true;
        // `flow.run(..., true)` differs from `last = false` only for `udiv`/`urem` decomposition (`divide.zig`),
        // `Borrow` copies in `thread.fits` (`!ssa.repeats` && `op == .copy`), and loop-header backedge threading.
        const ops = p.func.insts.items(.op);
        if (std.mem.findAny(ssa.Op, ops, &.{ .udiv, .urem }) != null) return true;
        if (hasBorrows(p.func)) return true;
        return hasCycle(p.func, p.scratch.allocator());
    }

    fn divisions(p: *Passes) !bool {
        if (!runs(.divisions)) return false;
        const run_late = runs(.facts) and try p.needsLateFlow();
        p.scratch.reset();
        const smaller = if (run_late) blk: {
            p.begin();
            const changed = try @import("flow.zig").run(p.allocator, p.func, p.scratch.allocator(), true);
            try p.done("flow", changed);
            break :blk changed;
        } else false;
        p.begin();
        const reduced = try fast_math.run(p.allocator, p.func, p.scratch.allocator());
        try p.done("fast_math", reduced != 0);
        p.stats.strength_reduced += reduced;
        return smaller or reduced != 0;
    }
};

test "pipeline short_settled and needsLateFlow track fixed points and late-flow triggers" {
    const t = std.testing;
    const a = t.allocator;
    const makeDiamond = struct {
        fn build(alloc: Allocator, kind: enum { plain, udiv, urem, borrow, cycle }) !Function {
            var b = try ssa.SsaBuilder.init(alloc, "late_flow", &.{ .u64, .u64 }, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const left = try b.createBlock();
            const right = try b.createBlock();
            const join = try b.createBlock();
            b.switchToBlock(entry);
            const p0 = try b.param(0);
            const p1 = try b.param(1);
            try b.branch(p0, left, right);
            b.switchToBlock(left);
            _ = switch (kind) {
                .udiv => try b.udiv(p0, try b.constU64(3)),
                .urem => try b.urem(p0, try b.constU64(3)),
                else => try b.add(p0, p1),
            };
            if (kind == .cycle) {
                try b.branch(p1, left, join);
            } else {
                try b.jump(join);
            }
            b.switchToBlock(right);
            try b.jump(join);
            b.switchToBlock(join);
            try b.ret(p1);
            var f = try b.finish();
            errdefer f.deinit(alloc);
            if (kind == .borrow) {
                for (f.insts.items(.op), 0..) |op, i| {
                    if (op == .add) {
                        f.insts.set(i, .{
                            .op = .copy,
                            .ty = .u64,
                            .lhs = f.insts.items(.lhs)[i],
                            .rhs = @bitCast(ssa.Borrow{ .input = 0, .bytes = 8, .alignment = 8, .counted = false }),
                            .aux = 1,
                        });
                        break;
                    }
                }
            }
            try ssa.validateFunc(alloc, &f, null);
            return f;
        }
    }.build;

    var scratch: ssa.jobs.Scratch = undefined;
    scratch.init(a);
    defer scratch.deinit();

    inline for (.{
        .{ .kind = .plain, .expect = false },
        .{ .kind = .udiv, .expect = true },
        .{ .kind = .urem, .expect = true },
        .{ .kind = .borrow, .expect = true },
        .{ .kind = .cycle, .expect = true },
    }) |tc| {
        var f = try makeDiamond(a, tc.kind);
        defer f.deinit(a);
        var p: Passes = .{
            .allocator = a,
            .func = &f,
            .scratch = &scratch,
            .callees = &.{},
            .module = null,
            .layout = true,
            .vectors = true,
            .trace = null,
        };
        // Unsettled flow always requests late flow.
        try t.expect(try p.needsLateFlow());
        // `short()` settles on a no-op body and `narrow()` settles `flow_settled` once `flow` stops changing IR.
        try t.expect(!try p.short());
        try t.expect(p.short_settled);
        try p.narrow(2);
        try t.expect(p.flow_settled);
        try t.expectEqual(tc.expect, try p.needsLateFlow());
        // Tracing always bypasses the late-flow skip.
        var trace_stub: Trace = .{ .enabled = false };
        defer trace_stub.arena.deinit();
        p.trace = &trace_stub;
        try t.expect(try p.needsLateFlow());
        p.trace = null;
        // Mutation invalidation clears both settled flags.
        p.invalidateSettled();
        try t.expect(!p.short_settled);
        try t.expect(!p.flow_settled);
        scratch.reset();
    }
}
