//! One function as structured code. Every value has a local, except a constant, which is written where it is read.
//!
//! A block that dominates others contains them (Ramsey, "Beyond Relooper", 2022): a loop header opens a `loop`, a block
//! where ways meet comes right behind the `block` that its predecessors leave, and every other one is written in the
//! place of its only branch. A loop with two ways in has no such form. Its function is a loop around a table of blocks.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const BitCount = @import("../ir/opt.zig").BitCount;
const wasm = @import("wasm.zig");
const vectors = @import("wasm_vectors.zig");
const Writer = wasm.Writer;
const Type = ssa.IrType;
const Inst = ssa.Inst;
const V = ssa.ValueId;
const NONE = ssa.NONE;
const A = std.mem.Allocator;
const math = std.math;
const mem = std.mem;

/// The first byte of each value type counts down from here: i32, i64, f32, f64, v128.
const first_type = 0x7f;
const groups = 5;
/// No engine takes a function with more.
const max_locals = 50_000;

const void_type = 0x40;
const code = @import("wasm_op.zig");

pub fn write(
    a: A,
    w: *Writer,
    module: *const ssa.Module,
    f: *const ssa.Function,
    layout: wasm.Layout,
    calls: *wasm.Calls,
) !void {
    if (f.convention != .system) return error.UnsupportedWasmFunction;
    if (f.machine) |m| {
        // What a vendor intrinsic stands for is an instruction of this machine between a load and a store.
        if (!m.vendor or m.refs.len != 0 or m.fields.len != 0) return error.UnsupportedWasmFunction;
        try w.byte(0);
        return w.slice(m.code);
    }
    // The optimizer took the body, because nothing calls it.
    if (f.absent()) return w.slice(&.{ 0, code.trap, code.end });
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const temp = arena.allocator();
    const params = @as(u32, f.param_count) + @intFromBool(layout.stack());
    if (f.insts.len > math.maxInt(u32) - params) return error.WasmBodyTooLarge;
    try ssa.validateFunc(a, f, module);
    if (f.insts.items(.op)[1] == .phi) return error.InvalidWasmBlock;

    var dom = try ssa.computeDominators(temp, f);
    const structured = reducible(f, &dom);
    var lowered = f.*;
    var body: Body = .{
        .w = w,
        .f = &lowered,
        .module = module,
        .layout = layout,
        .calls = calls,
        .dispatcher = params,
    };
    // Only reachable instructions have had their operands validated.
    if (dom.rpo_order.len == f.blocks.items.len) body.choices = try selectOperations(temp, f, &lowered);
    try body.assign(temp, params, structured);
    try body.frames();
    if (structured) try body.nest(temp, &dom) else try body.dispatch();
    try w.byte(code.end);
}

/// Whether every branch backwards goes to a block that dominates where it comes from.
fn reducible(f: *const ssa.Function, dom: *const ssa.DomInfo) bool {
    for (dom.rpo_order) |from| {
        for (f.terminator(from).edges()) |to| {
            if (to == NONE) continue;
            if (dom.rpo_num[to] <= dom.rpo_num[from] and !dom.dominates(to, from)) return false;
        }
    }
    return true;
}

pub fn group(t: Type) !u8 {
    return first_type - try wasm.valueType(t);
}

const Choice = union(enum) { ordinary, dead, mask_input, count: Count, compare: vectors.Comparison };

const Count = enum(u8) {
    low_ones,
    low_ones32,
    clz32 = 0x67,
    popcnt32 = 0x69,
    clz64 = 0x79,
    popcnt64 = 0x7b,

    fn select(pattern: BitCount, i: V, x: *Inst) ?Count {
        const count = pattern.count(i) orelse return null;
        const src = if (count.kind == .trailing)
            (if (count.wide) pattern.source(i, u64) else pattern.source(i, u32)).?
        else
            count.src;
        x.* = .{ .op = .copy, .ty = .u64, .lhs = src };
        return switch (count.kind) {
            .ones => if (count.wide) .popcnt64 else .popcnt32,
            .leading => if (count.wide) .clz64 else .clz32,
            .trailing => if (count.wide) .low_ones else .low_ones32,
        };
    }

    fn emit(count: Count, b: *Body, x: Inst) !void {
        std.debug.assert(x.op == .copy);
        std.debug.assert(x.ty == .u64);
        if (count == .low_ones) {
            // V8 on arm64 calls a helper for i64.ctz. The mask already
            // consists of low ones, so its bit length gives the count,
            // including the all-ones mask for a zero input.
            try b.w.byte(code.i64_const);
            try b.w.sleb(64);
            try b.get(x.lhs, .u64);
            try b.w.byte(@backingInt(Count.clz64));
            return b.w.byte(code.i64_sub);
        }
        if (count == .low_ones32) {
            try b.w.byte(code.i32_const);
            try b.w.sleb(32);
            try b.get(x.lhs, .u32);
            try b.w.byte(@backingInt(Count.clz32));
            try b.w.byte(code.i32_sub);
            return b.w.byte(code.extend_u);
        }
        const narrow = @backingInt(count) <= @backingInt(Count.popcnt32);
        try b.get(x.lhs, if (narrow) .u32 else .u64);
        try b.w.byte(@backingInt(count));
        if (narrow) try b.w.byte(code.extend_u);
    }
};

fn wordPattern(a: A, f: *const ssa.Function) !BitCount {
    var pattern = BitCount.init(f);
    if (mem.findScalar(ssa.Op, pattern.ops, .lsr) == null) return pattern;
    // The identities use word arithmetic with explicit masks. A narrower
    // operation may truncate earlier, so never look through one.
    const ops = try a.dupe(ssa.Op, pattern.ops);
    for (ops, f.insts.items(.ty)) |*op, ty| {
        if (ty != .u64) op.* = .nop;
    }
    pattern.ops = ops;
    return pattern;
}

/// Present the actual operands to use counting without changing the caller's SSA.
fn selectOperations(a: A, f: *const ssa.Function, lowered: *ssa.Function) ![]Choice {
    var choices: []Choice = &.{};
    const pattern = try wordPattern(a, f);
    for (f.insts.items(.op), 0..) |op, i| {
        if (op != .lsr and op != .v128) continue;
        var x = f.insts.get(i);
        const choice: Choice = if (op == .lsr)
            .{ .count = Count.select(pattern, @intCast(i), &x) orelse continue }
        else
            .{ .compare = vectors.comparison(f, &x) orelse continue };
        if (choices.len == 0) {
            choices = try a.alloc(Choice, f.insts.len);
            @memset(choices, .ordinary);
            lowered.insts = try f.insts.clone(a);
        }
        if (choice == .compare) {
            // Only the matched splat and difference (or splat and equality) may go.
            // A matched equality keeps its own selection if another reader needs it.
            const mask = f.insts.get(i);
            for ([_]V{ mask.lhs, mask.rhs }) |v| {
                if (choices[v] == .ordinary) choices[v] = .mask_input;
            }
        }
        choices[i] = choice;
        lowered.insts.set(i, x);
    }
    return choices;
}

pub const Body = struct {
    w: *Writer,
    module: *const ssa.Module,
    calls: *wasm.Calls,
    f: *const ssa.Function,
    layout: wasm.Layout,
    /// Of a function that `dispatch` writes: the number of the next block.
    dispatcher: u32,
    locals: []u32 = &.{},
    /// How many operands read each value.
    uses: []u32 = &.{},
    choices: []Choice = &.{},
    /// A word of memory that every reader takes for a float is one from the start.
    floats: []bool = &.{},
    /// Two words and a vector for the operations that take several steps.
    words: u32 = NONE,
    vector: u32 = NONE,
    frame: u32 = 0,
    /// The last `local.set`, while nothing follows it. The next read of that local takes the value from the stack.
    last: struct { at: usize = 0, len: usize = 0, local: u32 = NONE } = .{},
    /// The operation at hand reads an operand more than once.
    again: bool = false,
    nested: Nested = .{},

    // Locals

    fn choiceAt(b: *const Body, i: usize) Choice {
        return if (b.choices.len == 0) .ordinary else b.choices[i];
    }

    fn assign(b: *Body, a: A, params: u32, structured: bool) !void {
        const f = b.f;
        const ops = f.insts.items(.op);
        const types = f.insts.items(.ty);
        b.locals = try a.alloc(u32, f.insts.len);
        @memset(b.locals, NONE);
        b.uses = try a.alloc(u32, f.insts.len);
        @memset(b.uses, 0);
        for (0..f.insts.len) |user| {
            var inputs = f.operands(user);
            while (inputs.next()) |input| {
                if (input.value < b.uses.len) {
                    b.uses[input.value] += 1;
                }
            }
        }
        var has_counts = false;
        for (b.choices, 0..) |*choice, i| {
            switch (choice.*) {
                .count => has_counts = true,
                .compare, .mask_input => if (b.uses[i] == 0) {
                    choice.* = .dead;
                },
                else => {},
            }
        }
        if (has_counts) try BitCount.prune(a, f, b.choices, b.uses);
        try b.findFloats(a);

        var counts: [groups]u32 = @splat(0);
        counts[0] = @intFromBool(!structured);
        var words: u32 = 0;
        var vector: u32 = 0;
        for (ops, types) |op, t| {
            if (t == .pair64 or op == .umulh or op == .smulh or op == .memchr) words = 2;
            if (op == .syscall or op == .vector or op == .v128) vector = 1;
            if (op == .syscall or op == .vector) words = 2;
        }
        counts[1] += words;
        counts[4] += vector;
        for (0..ops.len) |i| {
            if (b.holds(i)) {
                counts[try b.home(i)] += 1;
            }
        }
        var total: u32 = params;
        for (counts) |n| total += n;
        if (total > max_locals) return error.WasmTooManyLocals;
        try b.w.uleb(@intCast(counts.len - mem.countScalar(u32, &counts, 0)));
        var next: u32 = params;
        for (&counts, 0..) |*count, i| {
            const start = next;
            if (count.* != 0) {
                try b.w.uleb(count.*);
                try b.w.byte(first_type - @as(u8, @intCast(i)));
            }
            next += count.*;
            count.* = start;
        }
        // The dispatcher is the first i32, which starts as zero.
        counts[0] += @intFromBool(!structured);
        if (words != 0) b.words = counts[1];
        if (vector != 0) b.vector = counts[4];
        counts[1] += words;
        counts[4] += vector;
        // Phi inputs can refer to later blocks. Number after dominance validation.
        for (ops, 0..) |op, i| {
            if (op == .param) {
                const index = f.insts.items(.aux)[i];
                if (index >= f.param_count or types[i] != f.param_types[index]) return error.InvalidWasmParameter;
                b.locals[i] = index;
            } else if (b.holds(i)) {
                const local = &counts[try b.home(i)];
                b.locals[i] = local.*;
                local.* += 1;
            }
        }
    }

    /// Whether instruction `i` makes a value that has a local of its own.
    fn holds(b: *const Body, i: usize) bool {
        if (b.choiceAt(i) == .dead) return false;
        const op = b.f.insts.items(.op)[i];
        const t = b.f.insts.items(.ty)[i];
        return op != .param and op != .const_u64 and op.producesValue() and t != .void and t != .pair64;
    }

    fn home(b: *const Body, i: usize) !u8 {
        const t = b.f.insts.items(.ty)[i];
        if (b.floats[i]) return group(if (b.f.insts.items(.op)[i] == .load32) .f32 else .f64);
        return group(t);
    }

    fn findFloats(b: *Body, a: A) !void {
        const f = b.f;
        const ops = f.insts.items(.op);
        const types = f.insts.items(.ty);
        b.floats = try a.alloc(bool, ops.len);
        for (b.floats, ops, types, b.uses) |*to, op, t, n| {
            to.* = (op == .load32 or op == .load64) and (t == .u64 or t == .ptr) and n != 0;
        }
        for (ops, types, 0..) |op, t, user| {
            var inputs = f.operands(user);
            while (inputs.next()) |input| {
                const v = input.value;
                if (v >= ops.len or !b.floats[v]) continue;
                const wanted: Type = if (ops[v] == .load32) .f32 else .f64;
                if (op != .reinterpret or t != wanted) b.floats[v] = false;
            }
        }
    }

    fn frames(b: *Body) !void {
        const f = b.f;
        for (f.insts.items(.op), f.insts.items(.ty), 0..) |op, t, i| {
            if (op != .stack_alloc) continue;
            if (t != .ptr) return error.WasmTypeMismatch;
            const x = f.insts.get(i);
            if (x.aux != NONE) return error.UnsupportedWasmOperation;
            const start = mem.alignForward(u32, b.frame, x.rhs);
            const len = @max(x.lhs, 1);
            if (len > wasm.Layout.stack_limit - wasm.Layout.page - start) return error.WasmFrameTooLarge;
            b.frame = start + len;
            if (b.uses[i] == 0) continue;
            try b.frameAddress(start);
            try b.set(@intCast(i));
        }
        if (b.frame == 0) return;
        b.frame = mem.alignForward(u32, b.frame, b.layout.stack_align);
        try b.frameAddress(b.frame);
        try b.w.byte(code.i64_const);
        try b.w.sleb(wasm.Layout.stack_limit);
        // Trap before using an exhausted frame.
        try b.w.slice(&.{ code.i64_gt_u, code.if_, void_type, code.trap, code.end });
    }

    pub fn frameAddress(b: *const Body, offset: u32) !void {
        try b.w.byte(code.get);
        try b.w.uleb(b.f.param_count);
        if (offset != 0) {
            try b.w.byte(code.i64_const);
            try b.w.sleb(offset);
            try b.w.byte(code.i64_add);
        }
    }

    // Blocks

    /// What is left to write, the next one last.
    const Step = union(enum) {
        tree: u32,
        edge: struct { from: u32, to: u32 },
        end,
    };
    const Nested = struct {
        steps: std.ArrayList(Step) = .empty,
        depth: u32 = 0,
        /// How deep the `block` lies that ends where this one starts, and the `loop` of this one.
        before: []u32 = &.{},
        around: []u32 = &.{},
        /// Several ways lead here forwards.
        meets: []bool = &.{},
        header: []bool = &.{},
        /// The dominated blocks where ways meet, first by the block that dominates them and then by their order.
        inner: []u32 = &.{},
        inner_at: []u32 = &.{},
        size: []u32 = &.{},
    };

    fn nest(b: *Body, a: A, dom: *const ssa.DomInfo) !void {
        const f = b.f;
        const count = f.blocks.items.len;
        const n = &b.nested;
        inline for (.{ "before", "around", "inner", "size" }) |name| @field(n, name) = try a.alloc(u32, count);
        n.inner_at = try a.alloc(u32, count + 1);
        n.meets = try a.alloc(bool, count);
        n.header = try a.alloc(bool, count);
        const ways = try a.alloc(u32, count);
        @memset(ways, 0);
        @memset(n.header, false);
        for (dom.rpo_order) |from| {
            for (f.terminator(from).edges()) |to| {
                if (to == NONE) continue;
                if (dom.rpo_num[to] <= dom.rpo_num[from]) n.header[to] = true else ways[to] += 1;
            }
        }
        @memset(n.inner_at, 0);
        @memset(n.size, 1);
        for (ways, n.meets, 0..) |k, *to, i| {
            to.* = k > 1;
            if (to.*) n.inner_at[dom.idom[i] + 1] += 1;
        }
        for (1..n.inner_at.len) |i| n.inner_at[i] += n.inner_at[i - 1];
        const filled = try a.dupe(u32, n.inner_at);
        for (dom.rpo_order) |i| {
            if (n.meets[i]) {
                n.inner[filled[dom.idom[i]]] = i;
                filled[dom.idom[i]] += 1;
            }
        }
        var k = dom.rpo_order.len;
        while (k > 1) {
            k -= 1;
            n.size[dom.idom[dom.rpo_order[k]]] += n.size[dom.rpo_order[k]];
        }

        try n.steps.append(a, .{ .tree = 0 });
        var closed = false;
        while (n.steps.pop()) |step| switch (step) {
            .end => {
                try b.w.byte(code.end);
                n.depth -= 1;
                closed = true;
            },
            .edge => |e| {
                try b.follow(a, dom, e.from, e.to);
                closed = false;
            },
            .tree => |id| {
                try b.tree(a, dom, id);
                closed = false;
            },
        };
        std.debug.assert(n.depth == 0);
        // The checker does not see that no way comes out here.
        if (closed) try b.w.byte(code.trap);
    }

    fn tree(b: *Body, a: A, dom: *const ssa.DomInfo, id: u32) !void {
        const n = &b.nested;
        if (n.header[id]) {
            n.around[id] = n.depth;
            try b.open(code.loop);
            try n.steps.append(a, .end);
        }
        const inner = n.inner[n.inner_at[id]..n.inner_at[id + 1]];
        var k = inner.len;
        while (k != 0) {
            k -= 1;
            n.before[inner[k]] = n.depth;
            try b.open(code.block);
            try n.steps.append(a, .{ .tree = inner[k] });
            try n.steps.append(a, .end);
        }
        try b.instructions(id);
        const end = b.f.terminator(id);
        switch (end.op.terminator() orelse return error.InvalidWasmBlock) {
            .jump => try b.follow(a, dom, id, end.aux),
            .branch => if (end.rhs == end.aux) try b.follow(a, dom, id, end.aux) else try b.choose(a, dom, id, end),
            else => try b.leave(end, n.steps.items.len == 0),
        }
    }

    fn open(b: *Body, op: u8) !void {
        try b.w.slice(&.{ op, void_type });
        b.nested.depth += 1;
    }

    fn choose(b: *Body, a: A, dom: *const ssa.DomInfo, id: u32, end: Inst) !void {
        const n = &b.nested;
        const targets = [2]u32{ end.rhs, end.aux };
        var weight: [2]u32 = undefined;
        for (targets, &weight) |to, *x| {
            x.* = if (!b.jumps(dom, id, to))
                n.size[to] + 1
            else
                @intFromBool(b.f.insts.items(.op)[b.f.blocks.items[to].inst_start + 1] == .phi);
        }
        // The shorter way goes inside, so that a long chain of tests stays flat.
        const inside: usize = @intFromBool(weight[1] < weight[0]);
        try b.condition(end.lhs, inside == 1);
        if (weight[inside] == 0) {
            try b.w.byte(code.br_if);
            try b.w.uleb(b.distance(dom, id, targets[inside]));
            return b.follow(a, dom, id, targets[1 - inside]);
        }
        try b.open(code.if_);
        try n.steps.append(a, .{ .edge = .{ .from = id, .to = targets[1 - inside] } });
        try n.steps.append(a, .end);
        try b.follow(a, dom, id, targets[inside]);
    }

    /// Whether the way to `to` is a branch, and not the place where `to` is written.
    fn jumps(b: *const Body, dom: *const ssa.DomInfo, from: u32, to: u32) bool {
        return b.nested.meets[to] or dom.rpo_num[to] <= dom.rpo_num[from];
    }

    fn distance(b: *const Body, dom: *const ssa.DomInfo, from: u32, to: u32) u32 {
        const at = if (dom.rpo_num[to] <= dom.rpo_num[from]) b.nested.around[to] else b.nested.before[to];
        return b.nested.depth - 1 - at;
    }

    fn follow(b: *Body, a: A, dom: *const ssa.DomInfo, from: u32, to: u32) !void {
        const n = &b.nested;
        try b.moves(from, to);
        if (!b.jumps(dom, from, to)) return n.steps.append(a, .{ .tree = to });
        const labels = b.distance(dom, from, to);
        const forward = dom.rpo_num[to] > dom.rpo_num[from];
        // Its block ends right here.
        if (forward and labels == 0 and n.steps.items.len != 0 and n.steps.items[n.steps.items.len - 1] == .end) return;
        try b.w.byte(code.br);
        try b.w.uleb(labels);
    }

    fn leave(b: *Body, end: Inst, outermost: bool) !void {
        switch (end.op.terminator() orelse return error.InvalidWasmBlock) {
            .ret => {
                // The call before it left the function already.
                if (end.rhs == ssa.TAIL) return;
                if (b.f.ret_type == .pair64) {
                    if (!b.f.pairSlot(end.lhs, .pair64)) return error.UnsupportedWasmControlFlow;
                    for ([_]u32{ 0, 8 }) |offset| {
                        try b.address(end.lhs);
                        try b.access(0x29, 3, offset);
                    }
                } else if (b.f.ret_type != .void) try b.get(end.lhs, b.f.ret_type);
                if (!outermost) try b.w.byte(code.ret);
            },
            .trap => try b.w.byte(code.trap),
            .unwind => return error.UnsupportedWasmControlFlow,
            .jump, .branch => unreachable,
        }
    }

    /// Label zero is innermost. Once its block closes, the next label is depth zero. Only a branch backwards needs
    /// the table.
    fn dispatch(b: *Body) !void {
        const w = b.w;
        const blocks = b.f.blocks.items;
        try w.slice(&.{ code.loop, void_type });
        for (0..blocks.len) |_| try w.slice(&.{ code.block, void_type });
        try w.byte(code.get);
        try w.uleb(b.dispatcher);
        try w.byte(code.br_table);
        try w.uleb(@intCast(blocks.len));
        for (0..blocks.len) |i| try w.uleb(@intCast(i));
        try w.byte(0); // default
        for (0..blocks.len) |index| {
            const id: u32 = @intCast(index);
            try w.byte(code.end);
            try b.instructions(id);
            const end = b.f.terminator(id);
            switch (end.op.terminator() orelse return error.InvalidWasmBlock) {
                .jump => try b.jump(id, end.aux, 0),
                .branch => {
                    try b.condition(end.lhs, false);
                    try w.slice(&.{ code.if_, void_type });
                    try b.jump(id, end.rhs, 1);
                    try w.byte(code.end);
                    try b.jump(id, end.aux, 0);
                },
                else => try b.leave(end, false),
            }
        }
        try w.slice(&.{ code.end, code.trap });
    }

    fn jump(b: *Body, from: u32, to: u32, nesting: u32) !void {
        try b.moves(from, to);
        if (to == from + 1 and nesting == 0) return;
        const backward = to <= from;
        if (backward) {
            try b.w.byte(code.i32_const);
            try b.w.sleb(@as(i32, @bitCast(to)));
            try b.w.byte(code.set);
            try b.w.uleb(b.dispatcher);
        }
        const target: u32 = if (backward) @intCast(b.f.blocks.items.len) else to;
        try b.w.byte(code.br);
        try b.w.uleb(target - from - 1 + nesting);
    }

    /// Puts all incoming values on the operand stack before it writes any local. This also handles a swap on a back
    /// edge.
    fn moves(b: *Body, from: u32, to: u32) !void {
        const blocks = b.f.blocks.items;
        if (to >= blocks.len) return error.InvalidWasmBlock;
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
    }

    fn instructions(b: *Body, id: u32) !void {
        const block = b.f.blocks.items[id];
        for (block.inst_start + 1..block.inst_end - 1) |i| {
            const x = b.f.insts.get(i);
            switch (x.op) {
                .nop, .param, .phi, .stack_alloc, .const_u64, .atomic_fence => continue,
                else => {},
            }
            b.again = false;
            switch (b.choiceAt(i)) {
                .dead => continue,
                .ordinary, .mask_input => try b.emit(@intCast(i), x),
                .count => |count| try count.emit(b, x),
                .compare => |comparison| try comparison.emit(b, x),
            }
            if (x.op.producesValue() and x.ty != .void and x.ty != .pair64) try b.set(@intCast(i));
        }
        b.again = false;
    }

    // Values

    pub fn set(b: *Body, id: V) !void {
        if (b.locals[id] == NONE) return error.InvalidWasmOperand;
        try b.setLocal(b.locals[id]);
    }

    pub fn setLocal(b: *Body, local: u32) !void {
        const at = b.w.bytes.items.len;
        try b.w.byte(code.set);
        try b.w.uleb(local);
        b.last = .{ .at = at, .len = b.w.bytes.items.len, .local = local };
    }

    pub fn getLocal(b: *Body, local: u32) !void {
        try b.w.byte(code.get);
        try b.w.uleb(local);
    }

    /// The local of `v` as it is.
    fn read(b: *Body, v: V) !void {
        const local = b.locals[v];
        const bytes = &b.w.bytes;
        if (b.last.local == local and b.last.len == bytes.items.len) {
            if (b.uses[v] == 1 and !b.again) {
                bytes.shrinkRetainingCapacity(b.last.at);
            } else {
                bytes.items[b.last.at] = code.tee;
            }
            b.last = .{};
            return;
        }
        try b.getLocal(local);
    }

    pub fn typeOf(b: *const Body, v: V) !Type {
        if (v >= b.locals.len or (b.locals[v] == NONE and b.f.insts.items(.op)[v] != .const_u64)) {
            return error.InvalidWasmOperand;
        }
        return b.f.insts.items(.ty)[v];
    }

    fn constant(b: *const Body, v: V) ?u64 {
        return if (b.f.insts.items(.op)[v] == .const_u64) b.f.constValueAt(v) else null;
    }

    pub fn get(b: *Body, v: V, t: Type) !void {
        const actual = try b.typeOf(v);
        const from = try wasm.valueType(actual);
        const to = try wasm.valueType(t);
        if (b.constant(v)) |value| {
            const whole = actual.isInt() or actual == .ptr;
            if (from != to and !(whole and (t.isInt() or t == .ptr))) return error.WasmTypeMismatch;
            return b.number(
                t,
                if (actual == .i1 or actual.byteWidth() < 8 and whole) value & math.maxInt(u32) else value,
            );
        }
        if (b.floats[v]) return error.WasmTypeMismatch;
        try b.read(v);
        if (from == to) return;
        if (!(actual.isInt() or actual == .ptr) or !(t.isInt() or t == .ptr)) return error.WasmTypeMismatch;
        try b.w.byte(if (to == wasm.i64_type) code.extend_u else code.wrap);
    }

    fn number(b: *Body, t: Type, value: u64) !void {
        const w = b.w;
        if (t.isFloat()) {
            var bytes: [8]u8 = undefined;
            mem.writeInt(u64, &bytes, value, .little);
            try w.byte(if (t == .f32) 0x43 else 0x44);
            try w.slice(bytes[0..t.byteWidth()]);
        } else if (t == .u64 or t == .ptr) {
            try w.byte(code.i64_const);
            try w.sleb(@bitCast(value));
        } else {
            try w.byte(code.i32_const);
            try w.sleb(@as(i32, @bitCast(@as(u32, @truncate(value)))));
        }
    }

    fn condition(b: *Body, v: V, inverse: bool) !void {
        const t = try b.typeOf(v);
        if (!t.isInt()) return error.WasmTypeMismatch;
        try b.get(v, t);
        if (inverse) {
            try b.w.byte(if (t == .u64) code.i64_eqz else code.i32_eqz);
        } else if (t == .u64) try b.w.slice(&.{ code.i64_const, 0, 0x52 }); // i64.ne
    }

    /// An address has no more than 32 bits: `Module.word` says that a register holds it without a sign.
    pub fn address(b: *Body, v: V) !void {
        try b.get(v, .u32);
    }

    pub fn access(b: *Body, op: u8, alignment: u8, offset: u32) !void {
        try b.w.slice(&.{ op, alignment });
        try b.w.uleb(offset);
    }

    // Operations

    fn memory(b: *Body, i: V, x: Inst) !void {
        try b.address(x.lhs);
        const alignment: u8 = @ctz(x.op.accessWidth());
        if (x.op.isStore()) {
            if (x.ty != .void) return error.WasmTypeMismatch;
            // Read the store's own operand. A reinterpret may already have consumed the last use of its input.
            const t = try b.typeOf(x.rhs);
            if (x.op == .store32 and t == .f32 or x.op == .store64 and t == .f64) {
                try b.get(x.rhs, t);
                return b.access(if (t == .f32) 0x38 else 0x39, alignment, x.aux);
            }
            try b.get(x.rhs, .u64);
            return b.access(switch (x.op) {
                .store8 => 0x3c,
                .store16 => 0x3d,
                .store32 => 0x3e,
                .store64 => 0x37,
                else => unreachable,
            }, alignment, x.aux);
        }
        const float = b.floats[i] or x.ty == .f32 and x.op == .load32 or x.ty == .f64 and x.op == .load64;
        if (x.ty != .u64 and x.ty != .ptr and !float) return error.WasmTypeMismatch;
        try b.access(if (float) (if (x.op == .load32) 0x2a else 0x2b) else switch (x.op) {
            .load8 => 0x31,
            .load16 => 0x33,
            .load32 => 0x35,
            .load64 => 0x29,
            else => unreachable,
        }, alignment, x.rhs);
    }

    /// The import that `v` is the address of.
    fn imported(b: *const Body, v: V) !?ssa.Import {
        var at = v;
        for (0..b.f.insts.len) |_| {
            if (at >= b.f.insts.len) return error.InvalidWasmOperand;
            const x = b.f.insts.get(at);
            switch (x.op) {
                .copy, .reinterpret => at = x.lhs,
                .extern_addr => {
                    if (x.lhs >= b.module.extern_syms.items.len) return error.InvalidWasmCall;
                    return try ssa.Import.parse(b.module.extern_syms.items[x.lhs]);
                },
                else => return null,
            }
        }
        return null;
    }

    fn call(b: *Body, i: V, x: Inst) !void {
        const all = b.f.call_args.items;
        if (x.rhs > ssa.MAX_PARAMS or x.lhs > all.len or x.rhs > all.len - x.lhs) return error.InvalidWasmCall;
        const pair = x.ty == .pair64;
        if (pair and (x.rhs == 0 or !b.f.pairSlot(all[x.lhs], .pair64))) return error.InvalidWasmCall;
        const args = all[x.lhs..][@intFromBool(pair)..x.rhs];
        const tail = b.f.tailCall(i);
        if (x.op == .call) {
            if (x.aux >= b.module.functions.items.len) return error.InvalidWasmCall;
            const target = &b.module.functions.items[x.aux];
            const machine = target.machine != null and target.ret_type == .void;
            if ((x.ty != target.ret_type and !machine) or args.len != target.param_count) return error.InvalidWasmCall;
            for (args, 0..) |arg, k| try b.get(arg, target.param_types[k]);
            // A tail call has this function's frame for its own.
            if (b.layout.stack()) try b.frameAddress(if (tail) 0 else b.frame);
            try b.w.byte(if (tail) code.return_call else code.call);
            try b.w.uleb(try b.calls.number(x.aux));
        } else {
            if (b.f.callConvention(i) != .system) return error.UnsupportedWasmOperation;
            if (try b.imported(x.aux)) |import| return b.library(import, args, x.ty);
            b.calls.indirect = true;
            var params: [ssa.MAX_PARAMS]Type = undefined;
            for (args, 0..) |arg, k| {
                params[k] = try b.typeOf(arg);
                try b.get(arg, params[k]);
            }
            const sig: wasm.Signature = .{ .params = params[0..args.len], .result = x.ty };
            if (b.layout.stack()) try b.frameAddress(if (tail) 0 else b.frame);
            try b.address(x.aux);
            // It checks null, bounds and the exact signature.
            try b.w.byte(if (tail) code.return_call_indirect else code.call_indirect);
            try b.w.uleb(try b.calls.typeId(sig, b.layout.stack()));
            try b.w.byte(0);
        }
        if (pair) {
            try b.setLocal(b.words + 1);
            try b.setLocal(b.words);
            for ([_]u32{ 0, 8 }, 0..) |offset, k| {
                try b.address(all[x.lhs]);
                try b.getLocal(b.words + @as(u32, @intCast(k)));
                try b.access(0x37, 3, offset);
            }
        }
    }

    /// The routines of C that have an instruction here, or one function in the module.
    fn library(b: *Body, import: ssa.Import, args: []const V, result: Type) !void {
        const w = b.w;
        if (result != .void and result != .u64 and result != .ptr and result != .u32) return error.InvalidWasmCall;
        const routine = wasm.Routine.of(import) orelse return error.UnresolvedWasmExternal;
        if (args.len != 3) return error.InvalidWasmCall;
        switch (routine) {
            .memcpy, .memmove, .memset => {
                for (args) |arg| try b.get(arg, .u32);
                try w.slice(if (routine == .memset) &.{ 0xfc, 11, 0 } else &.{ 0xfc, 10, 0, 0 });
                if (result != .void) try b.get(args[0], result);
            },
            .memcmp, .bcmp => {
                for (args) |arg| try b.get(arg, .u32);
                try w.byte(code.call);
                try w.uleb(try b.calls.compare());
                if (result == .void) try w.byte(0x1a) else if (result != .u32) try w.byte(code.extend_s);
            },
        }
    }

    fn emit(b: *Body, i: V, x: Inst) !void {
        const w = b.w;
        if (x.ty == .void and
            x.op.producesValue() and
            x.op != .call and
            x.op != .call_indirect and
            x.op != .vector and
            x.op != .syscall)
        {
            return error.UnsupportedWasmOperation;
        }
        switch (x.op) {
            .str_ptr, .global_addr => {
                if (x.ty != .ptr and x.ty != .u64) return error.WasmTypeMismatch;
                try w.byte(code.i64_const);
                try w.sleb(if (x.op == .str_ptr)
                    try wasm.Layout.address(b.layout.rodata, b.module.rodata.items.len, x.lhs, x.rhs)
                else
                    try wasm.Layout.address(b.layout.globals, b.module.globals.items.len, x.lhs, 0));
            },
            .thread_addr => {
                // There is one thread.
                const at = try b.module.threads.offset(x.lhs);
                try w.byte(code.i64_const);
                try w.sleb(try math.add(u32, b.layout.globals, try math.add(u32, b.module.threads.at, at)));
            },
            .load8, .load16, .load32, .load64, .store8, .store16, .store32, .store64 => try b.memory(i, x),
            .load128, .peek128 => {
                try b.address(x.lhs);
                try vectors.access(b, .load, x.rhs);
            },
            .store128 => {
                try b.address(x.lhs);
                try b.get(x.rhs, .u8x16);
                try vectors.access(b, .store, x.aux);
            },
            .gep => {
                if (x.ty != .ptr) return error.WasmTypeMismatch;
                try b.get(x.lhs, .u64);
                if (b.constant(x.rhs)) |index| {
                    try b.number(.u64, index *% x.aux);
                } else {
                    try b.get(x.rhs, .u64);
                    if (x.aux != 1) {
                        const shift = math.isPowerOfTwo(x.aux);
                        try b.number(.u64, if (shift) @ctz(x.aux) else x.aux);
                        try w.byte(if (shift) 0x86 else code.i64_mul);
                    }
                }
                try w.byte(code.i64_add);
            },
            .copy => try b.get(x.lhs, x.ty),
            .select => {
                try b.get(x.rhs, x.ty);
                try b.get(x.aux, x.ty);
                try b.condition(x.lhs, false);
                try w.byte(code.select);
            },
            .call, .call_indirect => try b.call(i, x),
            .fn_ptr => {
                if (x.ty != .ptr) return error.WasmTypeMismatch;
                try w.byte(code.i64_const);
                try w.sleb(try b.calls.slot(x.aux));
            },
            // Only a call can name it, and that reads the name.
            .extern_addr => {
                if (x.lhs >= b.module.extern_syms.items.len) return error.InvalidWasmCall;
                if (wasm.Routine.of(try ssa.Import.parse(b.module.extern_syms.items[x.lhs])) == null) {
                    return error.UnresolvedWasmExternal;
                }
                try w.slice(&.{ code.i64_const, 0 });
            },
            .add,
            .sub,
            .mul,
            .udiv,
            .sdiv,
            .urem,
            .bit_and,
            .bit_or,
            .bit_xor,
            .shl,
            .lsr,
            .asr,
            .ror,
            .cmp_eq,
            .cmp_ne,
            .cmp_lt,
            .cmp_le,
            .cmp_ult,
            .cmp_ule,
            .adds_c,
            .subs_b,
            => try b.integer(x),
            .ror32 => {
                try b.get(x.lhs, .u32);
                try b.get(x.rhs, .u32);
                try w.byte(0x78);
                if (try wasm.valueType(x.ty) == wasm.i64_type) try w.byte(code.extend_u);
            },
            .umulh, .smulh => try b.high(x.lhs, x.rhs, x.op == .smulh),
            .memchr => try b.search(x),
            .fadd, .fsub, .fmul, .fdiv, .fneg, .fsqrt, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => try b.floating(x),
            .reinterpret, .float_resize, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => try b.convert(x),
            .atomic_load,
            .atomic_store,
            .atomic_rmw_add,
            .atomic_rmw_sub,
            .atomic_rmw_xchg,
            .atomic_rmw_and,
            .atomic_rmw_or,
            .atomic_rmw_xor,
            .atomic_cas,
            => try b.atomic(i, x),
            .v128 => {
                b.again = true;
                try vectors.emit(b, x.aux, &.{ x.lhs, x.rhs }, .values, x.ty);
            },
            .vector => {
                b.again = true;
                try vectors.emit(b, x.aux, b.f.callArgsOf(i), .slots, x.ty);
            },
            .syscall => {
                const args = b.f.callArgsOf(i);
                if (x.aux != ssa.SMULH or args.len != 2) return error.UnsupportedWasmOperation;
                try b.high(args[0], args[1], true);
            },
            .block,
            .jump,
            .branch,
            .ret,
            .trap,
            .unwind,
            .phi,
            .caught,
            .atomic_fence,
            .param,
            .nop,
            .const_u64,
            .stack_alloc,
            => return error.UnsupportedWasmControlFlow,
            .encoded,
            .vfma,
            .argument_area,
            .sfi_load8,
            .sfi_load64,
            .sfi_store8,
            .sfi_store64,
            => return error.UnsupportedWasmOperation,
        }
    }

    fn integer(b: *Body, x: Inst) !void {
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
        b.again = x.op == .sdiv or x.op == .adds_c;
        if (x.op == .sdiv) {
            // Wasm traps on signed MIN / -1. SSA wraps, so negate for -1.
            try b.get(x.rhs, t);
            try b.number(t, math.maxInt(u64));
            try w.byte(if (wide) 0x51 else 0x46);
            try w.slice(&.{ code.if_, try wasm.valueType(t) });
            try b.number(t, 0);
            try b.get(x.lhs, t);
            try w.byte(if (wide) code.i64_sub else code.i32_sub);
            try w.byte(code.else_);
        }
        // What was just made is on the stack already, and may as well come first.
        const swapped = x.op.isCommutative() and x.op != .adds_c and x.lhs != x.rhs and b.constant(x.rhs) == null and
            b.last.len == w.bytes.items.len and b.last.local != NONE and b.last.local == b.locals[x.rhs];
        try b.get(if (swapped) x.rhs else x.lhs, t);
        try b.get(if (swapped) x.lhs else x.rhs, t);
        if (x.op == .adds_c) {
            try w.byte(if (wide) code.i64_add else code.i32_add);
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
            .ror => 0x78,
            .cmp_eq => 0x46,
            .cmp_ne => 0x47,
            .cmp_lt => 0x48,
            .cmp_ult, .adds_c, .subs_b => 0x49,
            .cmp_le => 0x4c,
            .cmp_ule => 0x4d,
            else => unreachable,
        };
        try w.byte(if (!wide) op else if (op < 0x60) op + 0x0b else op + 0x12);
        if (x.op == .sdiv) try w.byte(code.end);
        if (wide and (x.op == .adds_c or x.op == .subs_b)) try w.byte(code.extend_u);
    }

    /// The high word of a product, from those of the halves.
    fn high(b: *Body, x: V, y: V, signed: bool) !void {
        const w = b.w;
        b.again = true;
        const middle = b.words;
        const cross = b.words + 1;
        const low = math.maxInt(u32);
        // middle = high(x) * low(y) + (low(x) * low(y) >> 32), which cannot overflow.
        try b.shifted(x, 32);
        try b.masked(y, low);
        try w.byte(code.i64_mul);
        try b.masked(x, low);
        try b.masked(y, low);
        try w.byte(code.i64_mul);
        try b.number(.u64, 32);
        try w.slice(&.{ code.i64_shr_u, code.i64_add });
        try b.setLocal(middle);
        // cross = low(x) * high(y) + low(middle)
        try b.masked(x, low);
        try b.shifted(y, 32);
        try w.byte(code.i64_mul);
        try b.getLocal(middle);
        try b.number(.u64, low);
        try w.slice(&.{ code.i64_and, code.i64_add });
        try b.setLocal(cross);
        try b.shifted(x, 32);
        try b.shifted(y, 32);
        try w.byte(code.i64_mul);
        for ([_]u32{ middle, cross }) |local| {
            try b.getLocal(local);
            try b.number(.u64, 32);
            try w.slice(&.{ code.i64_shr_u, code.i64_add });
        }
        if (signed) {
            for ([_][2]V{ .{ x, y }, .{ y, x } }) |pair| {
                // A negative factor counts 2^64 too much.
                try b.get(pair[0], .u64);
                try b.number(.u64, 63);
                try w.byte(code.i64_shr_s);
                try b.get(pair[1], .u64);
                try w.slice(&.{ code.i64_and, code.i64_sub });
            }
        }
    }

    fn shifted(b: *Body, v: V, by: u64) !void {
        try b.get(v, .u64);
        try b.number(.u64, by);
        try b.w.byte(code.i64_shr_u);
    }

    fn masked(b: *Body, v: V, mask: u64) !void {
        try b.get(v, .u64);
        try b.number(.u64, mask);
        try b.w.byte(code.i64_and);
    }

    /// The index of the first equal byte, or the length.
    fn search(b: *Body, x: Inst) !void {
        const w = b.w;
        b.again = true;
        const at = b.words;
        try b.number(.u64, 0);
        try b.setLocal(at);
        try w.slice(&.{ code.block, void_type, code.loop, void_type });
        try b.getLocal(at);
        try b.get(x.aux, .u64);
        try w.slice(&.{ 0x5a, code.br_if, 1 }); // i64.ge_u
        try b.get(x.lhs, .u64);
        try b.getLocal(at);
        try w.slice(&.{ code.i64_add, code.wrap });
        try b.access(0x2d, 0, 0); // i32.load8_u
        try b.get(x.rhs, .u32);
        try b.number(.u32, 0xff);
        try w.slice(&.{ 0x71, 0x46, code.br_if, 1 }); // i32.and, i32.eq
        try b.getLocal(at);
        try b.number(.u64, 1);
        try w.byte(code.i64_add);
        try b.setLocal(at);
        try w.slice(&.{ code.br, 0, code.end, code.end });
        try b.getLocal(at);
    }

    /// One thread runs here, so no other sees memory between a load and the store after it.
    fn atomic(b: *Body, i: V, x: Inst) !void {
        const w = b.w;
        const t = if (x.op == .atomic_store and x.ty == .void) try b.typeOf(x.rhs) else x.ty;
        const width = t.atomicWidth() orelse if (t == .ptr) Type.AtomicWidth.double else return error.WasmTypeMismatch;
        const load: u8 = switch (width) {
            .byte => 0x2d,
            .half => 0x2f,
            .word => 0x28,
            .double => 0x29,
        };
        const store: u8 = switch (width) {
            .byte => 0x3a,
            .half => 0x3b,
            .word => 0x36,
            .double => 0x37,
        };
        const alignment = @backingInt(width);
        b.again = true;
        try b.address(x.lhs);
        if (x.op == .atomic_store) {
            try b.get(x.rhs, t);
            return b.access(store, alignment, 0);
        }
        try b.access(load, alignment, 0);
        if (x.op == .atomic_load) return;
        try b.set(i);
        if (x.op == .atomic_cas) {
            try b.get(i, t);
            try b.get(x.rhs, t);
            if (width == .byte or width == .half) {
                try b.number(.u32, if (width == .byte) 0xff else 0xffff);
                try w.byte(0x71); // i32.and
            }
            try w.slice(&.{ if (width == .double) 0x51 else 0x46, code.if_, void_type });
            try b.address(x.lhs);
            try b.get(x.aux, t);
            try b.access(store, alignment, 0);
            try w.byte(code.end);
        } else {
            try b.address(x.lhs);
            if (x.op != .atomic_rmw_xchg) try b.get(i, t);
            try b.get(x.rhs, t);
            const op: u8 = switch (x.op) {
                .atomic_rmw_add => 0x6a,
                .atomic_rmw_sub => 0x6b,
                .atomic_rmw_and => 0x71,
                .atomic_rmw_or => 0x72,
                .atomic_rmw_xor => 0x73,
                .atomic_rmw_xchg => 0,
                else => unreachable,
            };
            if (op != 0) try w.byte(if (width == .double) op + 0x12 else op);
            try b.access(store, alignment, 0);
        }
        try b.get(i, t);
    }

    fn floating(b: *Body, x: Inst) !void {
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

    fn convert(b: *Body, x: Inst) !void {
        const from = try b.typeOf(x.lhs);
        const to = x.ty;
        const w = b.w;
        if (x.op == .reinterpret and b.floats[x.lhs]) return b.read(x.lhs);
        if (x.op == .reinterpret and b.constant(x.lhs) != null) return b.number(to, b.constant(x.lhs).?);
        try b.get(x.lhs, from);
        switch (x.op) {
            .reinterpret => try w.reinterpret(from, to),
            .float_resize => {
                if (!from.isFloat() or !to.isFloat() or to == from) return error.WasmTypeMismatch;
                try w.byte(if (to == .f32) 0xb6 else 0xbb);
            },
            .i64_to_f64, .u64_to_f64 => {
                if (!from.isInt() or !to.isFloat()) return error.WasmTypeMismatch;
                // SSA interprets the sign at bit 63. A narrow value has zero
                // high bits, so converting its i32 directly needs no extension.
                if (from != .u64) return w.byte(if (to == .f32) 0xb3 else 0xb8);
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
