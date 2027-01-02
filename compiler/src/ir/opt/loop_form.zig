//! What a loop is. This reads one and changes nothing, and nothing else knows what a loop looks like: whoever wants to
//! run its turns in another way (`loop_plan.zig`) asks the form. The shape of the control flow is no condition. A loop
//! that the form does not know in every part is refused with a reason, since half of a loop is a guess.
//!
//! A word of a turn is a `Sum`: a constant, some values times a number each, and what every turn adds, modulo 2^64 as
//! the words themselves, so no overflow has to be excluded. The values are those from before the loop and those that a
//! turn makes in another way than by adding. So a counter, a pointer that walks and an index times a size are the same
//! thing, and two of them are compared by subtraction.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const facts = @import("facts.zig");
const induction = @import("induction.zig");
const loop_tree = @import("loop_tree.zig");
const memory = @import("memory_ssa.zig");
const cost = @import("cost.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const ArrayList = std.ArrayList;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const assert = std.debug.assert;
const math = std.math;
const mem = std.mem;

/// So many instructions of a loop are read. A longer one gains nothing from another way to run its turns.
pub const most_insts = 1024;
/// So many reads and writes of a turn are compared, each write with all of them.
pub const most_accesses = 64;

pub const Why = enum {
    /// Another loop runs inside.
    inner_loop,
    /// The callee may do anything.
    call,
    /// An instruction that the world can see: an atomic access, a system call.
    effect,
    /// More than `most_insts`, or a function that is too long for the facts.
    large,
    /// More than `most_accesses`.
    accesses,
    /// Control gets into the middle of it.
    two_ways_in,
    /// An instruction that this file has no word for.
    unknown,
};

pub const Refusal = struct { why: Why, at: Id = NONE };

/// A value times a number.
pub const Part = struct { value: Id, times: u64 };

/// What each turn adds: a constant, and at most one value from before the loop times a number.
pub const Step = struct {
    at: u64 = 0,
    by: ?Part = null,

    fn plus(x: Step, y: Step, times: u64) ?Step {
        const other: ?Part = if (y.by) |p|
            if (p.times *% times == 0) null else .{ .value = p.value, .times = p.times *% times }
        else
            null;
        var z: Step = .{ .at = x.at +% y.at *% times, .by = x.by orelse other };
        if (x.by) |p| {
            if (other) |q| {
                if (p.value != q.value) return null;
                const all = p.times +% q.times;
                z.by = if (all == 0) null else .{ .value = p.value, .times = all };
            }
        }
        return z;
    }

    pub fn none(s: Step) bool {
        return s.at == 0 and s.by == null;
    }

    pub fn eql(x: Step, y: Step) bool {
        return std.meta.eql(x, y);
    }
};

pub const Sum = struct {
    at: u64 = 0,
    /// By value, each once.
    parts: [most]Part = undefined,
    len: u8 = 0,
    turn: Step = .{},

    const most = 6;

    pub fn constant(c: u64) Sum {
        return .{ .at = c };
    }

    pub fn of(v: Id) Sum {
        var s: Sum = .{ .len = 1 };
        s.parts[0] = .{ .value = v, .times = 1 };
        return s;
    }

    pub fn list(s: *const Sum) []const Part {
        return s.parts[0..s.len];
    }

    /// `x + y * times`. Null when it has too many parts.
    pub fn plus(x: Sum, y: Sum, times: u64) ?Sum {
        var z: Sum = .{ .at = x.at +% y.at *% times, .turn = x.turn.plus(y.turn, times) orelse return null };
        var i: usize = 0;
        var k: usize = 0;
        while (i < x.len or k < y.len) {
            var p: Part = undefined;
            if (k == y.len or i < x.len and x.parts[i].value < y.parts[k].value) {
                p = x.parts[i];
                i += 1;
            } else {
                p = .{ .value = y.parts[k].value, .times = y.parts[k].times *% times };
                k += 1;
                if (i < x.len and x.parts[i].value == p.value) {
                    p.times +%= x.parts[i].times;
                    i += 1;
                }
            }
            if (p.times == 0) continue;
            if (z.len == most) return null;
            z.parts[z.len] = p;
            z.len += 1;
        }
        return z;
    }

    pub fn eql(x: Sum, y: Sum) bool {
        if (x.at != y.at or x.len != y.len or !x.turn.eql(y.turn)) return false;
        for (x.list(), y.list()) |p, q| if (!std.meta.eql(p, q)) return false;
        return true;
    }

    fn share(s: *const Sum, v: Id) u64 {
        for (s.list()) |p| if (p.value == v) return p.times;
        return 0;
    }

    /// `x - y` when that is a constant in every turn.
    pub fn less(x: Sum, y: Sum) ?i64 {
        const d = x.plus(y, math.maxInt(u64)) orelse return null;
        return if (d.len == 0 and d.turn.none()) @bitCast(d.at) else null;
    }
};

pub const Counter = struct {
    phi: Id,
    /// What it is in the first turn. Its own number in a sum means that too, where several ways lead in.
    from: Sum,
    step: Step,
};

pub const Carried = struct {
    phi: Id,
    kind: Kind,
    /// The turn before is needed in some turns only.
    sometimes: bool = false,
    /// A turn reads what the ones before made of it, for something else than the next one.
    running: bool = false,
    /// A branch asks in every turn whether the sum still is a word, and leaves if not.
    checked: bool = false,

    pub const Kind = enum {
        /// `x + y`, in words. The order of the turns does not matter to it or to the next five.
        add,
        mul,
        bit_and,
        bit_or,
        bit_xor,
        least,
        most,
        /// Of floats. Its order is what the program says.
        ordered,
        /// What the last turn made. With `running`, what the turn before made.
        last,
        /// Anything else: a turn needs all that the one before did.
        chain,
    };
};

pub const Access = struct {
    inst: Id,
    block: Block,
    width: u8,
    write: bool,
    /// It happens in each turn that gets to the end.
    always: bool,
    /// The value from before the loop that the address is made from. NONE where nothing tells which one that is.
    object: Id,
    /// The address of the first byte.
    place: Sum,
    how: How,
    /// How many bytes from the parts on that are known before the loop it can touch, where the rest is made in the
    /// turn.
    reach: ?u64 = null,
    /// The same where a question of the turn has compared the rest with a value from before the loop.
    below: ?Id = null,

    pub const How = enum {
        /// The same bytes in each turn.
        fixed,
        /// A constant further in each turn.
        steps,
        /// Further by what is only known when the loop starts.
        strided,
        /// The turn computes the index.
        scattered,
        /// Nobody knows where it goes. The turn may have found the address in memory.
        chased,
    };

    pub fn stride(a: Access) i64 {
        assert(a.how == .steps or a.how == .fixed);
        return @bitCast(a.place.turn.at);
    }
};

/// A write and another access, over different turns. In one turn they keep their order.
pub const Pair = struct {
    write: u32,
    other: u32,
    how: How,
    /// With `later`: so many turns later the bytes are read or written again.
    turns: u32 = 0,
    /// The other one reads in the same turn what the write has just put there.
    within: bool = false,

    pub const How = enum {
        /// Its type says so, or arithmetic.
        apart,
        /// One comparison before the loop tells.
        ask,
        later,
        /// Nothing tells.
        unknown,
    };
};

pub const Exit = struct {
    from: Block,
    to: Block,
    /// The condition, and what it is when the loop goes on.
    cond: Id,
    stays: bool,
    asks: Asks,
    /// Where it leads the program stops.
    panics: bool,
    /// Each turn that gets to the end has asked it.
    always: bool,

    pub const Asks = packed struct {
        /// Of counters and what is known before the loop. So the number of turns until then is known too.
        count: bool = false,
        /// Whether a sum still is a word.
        overflow: bool = false,
        /// Of what this turn read or computed.
        data: bool = false,
        /// Of what the turns before made.
        carried: bool = false,

        fn with(x: Asks, y: Asks) Asks {
            return @bitCast(@as(u4, @bitCast(x)) | @as(u4, @bitCast(y)));
        }

        pub fn onlyCount(x: Asks) bool {
            return @as(u4, @bitCast(x)) == @as(u4, @bitCast(Asks{ .count = true }));
        }
    };
};

pub const Form = struct {
    head: Block,
    /// In an order in which each comes behind those that lead to it. The head is the first.
    blocks: []const Block = &.{},
    refused: ?Refusal = null,
    insts: u32 = 0,
    /// Branches with both sides in the loop. With `steady` ones left out, whose answer is the same in each turn.
    forks: u32 = 0,
    steady: u32 = 0,
    /// It computes with vectors already.
    vectors: bool = false,
    counters: []const Counter = &.{},
    carried: []const Carried = &.{},
    accesses: []const Access = &.{},
    pairs: []const Pair = &.{},
    exits: []const Exit = &.{},
    /// What each value of the loop is as a sum, counters and all.
    sums: AutoHashMapUnmanaged(Id, Sum) = .empty,

    pub fn has(form: *const Form, b: Block) bool {
        return mem.findScalar(Block, form.blocks, b) != null;
    }

    /// The word is the same in each turn, or moves by the same step.
    pub fn regular(form: *const Form, r: *const Reader, s: Sum) bool {
        for (s.list()) |p| if (!form.fixed(r, p.value)) return false;
        return true;
    }

    /// Whether a part of a sum is known before the loop. A counter stands for what it starts with.
    pub fn fixed(form: *const Form, r: *const Reader, v: Id) bool {
        if (!form.has(r.store.home[v]) or r.f.insts.items(.op)[v] == .stack_alloc) return true;
        for (form.counters) |c| if (c.phi == v) return true;
        return false;
    }
};

/// Everything that is asked once for a function. Its memory is an arena of the caller.
pub const Reader = struct {
    a: A,
    f: *const F,
    callees: ssa.CalleeFacts,
    tree: ssa.DomInfo,
    nodes: []const loop_tree.Node,
    store: facts.Store,
    private: memory.Private = .{},

    /// Null when no block of the function is a loop, or when it is too long to ask.
    pub fn init(a: A, f: *const F, callees: ssa.CalleeFacts) !?*Reader {
        const r = try look(a, f, callees) orelse return null;
        return try r.know();
    }

    /// Only where the loops are. For `form` it has to `know` too.
    pub fn look(a: A, f: *const F, callees: ssa.CalleeFacts) !?*Reader {
        if (f.blocks.items.len < 2 or f.insts.len > cost.flow_insts) return null;
        const r = try a.create(Reader);
        r.* = .{
            .a = a,
            .f = f,
            .callees = callees,
            .tree = try ssa.computeDominators(a, f),
            .nodes = undefined,
            .store = undefined,
        };
        r.nodes = try loop_tree.build(a, f, &r.tree);
        for (r.nodes) |n| {
            if (n.header) break;
        } else return null;
        return r;
    }

    pub fn know(r: *Reader) !*Reader {
        r.store = try facts.init(r.a, r.f, &r.tree);
        try learn(&r.store);
        r.private = try memory.Private.init(r.a, r.f, r.callees, null);
        return r;
    }

    /// Whether the loop touches memory or carries doubles, and has nothing at first sight that `form` refuses. An
    /// innermost one without calls and vectors.
    pub fn plain(r: *const Reader, head: Block) bool {
        const ops = r.f.insts.items(.op);
        var insts: u32 = 0;
        var touches = false;
        var b = head;
        while (b != NONE) : (b = if (b == head) r.nodes[head].first else r.nodes[b].next) {
            if (b != head and r.nodes[b].header) return false;
            const info = r.f.blocks.items[b];
            insts += info.inst_end - info.inst_start - 1;
            if (insts > most_insts) return false;
            for (ops[info.inst_start + 1 .. info.inst_end], info.inst_start + 1..) |op, i| switch (op) {
                .call => if (!ssa.Attributes.movable(r.callees, r.f, @intCast(i))) return false,
                .vector, .v128, .vfma, .peek128, .encoded, .call_indirect => return false,
                else => {
                    if (op.isSideEffecting() and !op.isStore() and op.terminator() == null) return false;
                    touches = touches or op.accessWidth() != 0 or (op == .phi and r.f.insts.items(.ty)[i] == .f64);
                },
            };
        }
        return touches;
    }

    /// The heads of all loops, in the order in which control gets to them.
    pub fn heads(r: *const Reader) ![]const Block {
        var out: ArrayList(Block) = .empty;
        for (r.tree.rpo_order) |b| if (r.nodes[b].header) try out.append(r.a, b);
        return out.items;
    }

    /// The head of the innermost loop around `b`.
    pub fn around(r: *const Reader, b: Block) ?Block {
        if (r.nodes[b].header) return b;
        return if (r.nodes[b].parent == NONE) null else r.nodes[b].parent;
    }

    pub fn form(r: *Reader, head: Block) !Form {
        var b: Build = .{ .r = r, .f = r.f, .form = .{ .head = head } };
        b.read() catch |err| switch (err) {
            error.Refused => {},
            error.OutOfMemory => return error.OutOfMemory,
        };
        return b.form;
    }

    /// Refines `r.store` with dominating branch guards reaching `loop.head` (and its unique outside entry edge, if
    /// any). Callers must balance with `r.store.forget(case)`.
    pub fn enter(r: *Reader, loop: *const Form) !facts.Store.Case {
        const case = r.store.suppose();
        errdefer r.store.forget(case);
        var chain: ArrayList(Block) = .empty;
        var b = loop.head;
        while (b != 0 and chain.items.len < r.f.blocks.items.len) {
            try chain.append(r.a, b);
            const dom = r.tree.idom[b];
            if (dom == NONE or dom == b) break;
            b = dom;
        }
        var i = chain.items.len;
        while (i > 0) {
            i -= 1;
            const cur = chain.items[i];
            const preds = r.f.predsOf(cur);
            if (preds.len == 1) try passed(&r.store, preds[0], cur);
        }
        var outside: ?Block = null;
        var outside_count: usize = 0;
        for (r.f.predsOf(loop.head)) |p| {
            if (!loop.has(p)) {
                outside = p;
                outside_count += 1;
            }
        }
        if (outside_count == 1) try passed(&r.store, outside.?, loop.head);
        return case;
    }
};

/// What holds at each place, as `flow.zig` learns it, without a change.
fn learn(s: *facts.Store) !void {
    const f = s.f;
    s.scoped = true;
    defer s.scoped = false;
    const order = try s.a.alloc(Block, s.tree.rpo_order.len);
    for (s.tree.rpo_order) |b| order[s.tree.tin[b]] = b;
    var open: ArrayList(struct { last: u32, before: facts.Mark }) = .empty;
    for (order, 0..) |b, at| {
        while (open.items.len != 0 and open.getLast().last < at) s.leave(open.pop().?.before);
        try open.append(s.a, .{ .last = s.tree.tout[b], .before = s.mark() });
        s.setBlock(b);
        const preds = f.predsOf(b);
        if (b != 0 and preds.len == 1) try passed(s, preds[0], b);
        try induction.prove(s, b);
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end - 1) |i| try s.define(@intCast(i));
        for (f.terminator(b).edges()) |to| {
            if (to == NONE or f.insts.items(.op)[f.blocks.items[to].inst_start + 1] != .phi) continue;
            const case = s.suppose();
            defer s.forget(case);
            try passed(s, b, to);
            var phi = f.blocks.items[to].inst_start + 1;
            while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
                const x = f.insts.get(phi);
                for (f.phiArgsOf(phi), s.incoming[x.lhs..][0..x.rhs]) |arg, *range| {
                    if (arg.block == b) range.* = s.of(arg.value);
                }
            }
        }
    }
}

fn passed(s: *facts.Store, from: Block, to: Block) !void {
    const x = s.f.terminator(from);
    if (x.op != .branch or x.rhs == x.aux) return;
    const taken = x.rhs == to;
    try s.assume(x.lhs, taken, .{ .edge = .{ .branch = s.f.blocks.items[from].inst_end - 1, .taken = taken } });
}

const Build = struct {
    r: *Reader,
    f: *const F,
    form: Form,
    latches: ArrayList(Block) = .empty,
    phis: ArrayList(Id) = .empty,
    /// Which phis of the head a value of the loop is made from, by their place in `phis`. The last bit stands for all
    /// from there on, so what it says of one of them may be about another: that makes a chain of what is none.
    from: AutoHashMapUnmanaged(Id, u64) = .empty,
    /// Of each phi of the head that is no counter, the values between it and what the next turn starts with.
    between: AutoHashMapUnmanaged(Id, u64) = .empty,

    fn refuse(b: *Build, why: Why, at: Id) error{Refused} {
        b.form.refused = .{ .why = why, .at = at };
        return error.Refused;
    }

    fn read(b: *Build) !void {
        try b.members();
        try b.instructions();
        try b.count();
        try b.carry();
        try b.settle();
        try b.leave();
        try b.runs();
        try b.touch();
        try b.compare();
    }

    fn inside(b: *const Build, v: Id) bool {
        return b.form.has(b.r.store.home[v]);
    }

    // Blocks

    fn members(b: *Build) !void {
        const r = b.r;
        var list: ArrayList(Block) = .empty;
        try list.append(r.a, b.form.head);
        var inner = false;
        var child = r.nodes[b.form.head].first;
        while (child != NONE) : (child = r.nodes[child].next) {
            inner = inner or r.nodes[child].header;
            try list.append(r.a, child);
        }
        const nums = r.tree.rpo_num;
        mem.sortUnstable(Block, list.items, nums, struct {
            fn before(n: []const u32, x: Block, y: Block) bool {
                return n[x] < n[y];
            }
        }.before);
        assert(list.items[0] == b.form.head);
        b.form.blocks = list.items;
        for (list.items) |m| b.form.insts += b.f.blocks.items[m].inst_end - b.f.blocks.items[m].inst_start - 1;
        if (inner) return b.refuse(.inner_loop, NONE);
        if (b.form.insts > most_insts) return b.refuse(.large, NONE);
        for (list.items) |m| {
            for (b.f.predsOf(m)) |p| {
                if (nums[p] == NONE) continue;
                if (m == b.form.head) {
                    if (b.form.has(p)) try b.latches.append(r.a, p);
                    continue;
                }
                // A way back that is none of a loop, or a way in beside the head.
                if (!b.form.has(p) or nums[p] >= nums[m]) return b.refuse(.two_ways_in, NONE);
            }
        }
        assert(b.latches.items.len != 0);
    }

    fn always(b: *const Build, m: Block) bool {
        for (b.latches.items) |l| if (!b.r.tree.dominates(m, l)) return false;
        return true;
    }

    // Values

    fn bit(k: usize) u64 {
        return @as(u64, 1) << @intCast(@min(k, 63));
    }

    fn made(b: *const Build, v: Id) u64 {
        return b.from.get(v) orelse 0;
    }

    fn sum(b: *const Build, v: Id) Sum {
        return b.form.sums.get(v) orelse .of(v);
    }

    fn instructions(b: *Build) !void {
        const r = b.r;
        const f = b.f;
        for (b.form.blocks) |m| {
            const info = f.blocks.items[m];
            const asked = if (m == b.form.head) 0 else b.decides(m);
            for (info.inst_start + 1..info.inst_end) |i| {
                const id: Id = @intCast(i);
                const x = f.insts.get(i);
                if (x.op == .phi and m == b.form.head) {
                    try b.from.put(r.a, id, bit(b.phis.items.len));
                    try b.phis.append(r.a, id);
                    try b.form.sums.put(r.a, id, .of(id));
                    continue;
                }
                try b.known(id, x);
                var mask: u64 = if (x.op == .phi) asked else 0;
                var inputs = f.operands(id);
                while (inputs.next()) |input| {
                    if (input.value >= f.insts.len) continue;
                    if (b.inside(input.value)) mask |= b.made(input.value) else if (!b.form.sums.contains(input.value))
                        try b.form.sums.put(r.a, input.value, b.outer(input.value, 8));
                }
                if (mask != 0) try b.from.put(r.a, id, mask);
                if (x.op.producesValue()) try b.form.sums.put(r.a, id, b.add(id, x) orelse .of(id));
            }
        }
        for (b.phis.items) |phi| {
            for (f.phiArgsOf(phi)) |arg| {
                if (!b.inside(arg.value) and !b.form.sums.contains(arg.value)) {
                    try b.form.sums.put(r.a, arg.value, b.outer(arg.value, 8));
                }
            }
        }
    }

    /// Whether this file knows what the instruction does to the world.
    fn known(b: *Build, id: Id, x: ssa.Inst) !void {
        b.form.vectors = b.form.vectors or x.ty.isVector();
        switch (x.op) {
            .nop, .jump, .branch, .phi => {},
            .call => if (!ssa.Attributes.movable(b.r.callees, b.f, id)) return b.refuse(.call, id),
            .call_indirect => return b.refuse(.call, id),
            .vector, .v128, .vfma, .peek128, .encoded => b.form.vectors = true,
            // Its place in the frame is one for all turns.
            .stack_alloc => if (x.aux != NONE) return b.refuse(.effect, id),
            .argument_area, .memchr, .caught, .unwind, .ret, .trap, .block => return b.refuse(.effect, id),
            .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => return b.refuse(.unknown, id),
            else => if (x.op.isSideEffecting() and !x.op.isStore()) return b.refuse(.effect, id),
        }
        if (x.op == .branch and b.form.has(x.rhs) and b.form.has(x.aux) and x.rhs != x.aux) {
            const same = !b.inside(x.lhs);
            b.form.steady += @intFromBool(same);
            b.form.forks += @intFromBool(!same);
        }
    }

    /// What decides which way control came to `m`: the branches between it and the block above all these ways.
    fn decides(b: *const Build, m: Block) u64 {
        const r = b.r;
        const top = r.tree.idom[m];
        var mask: u64 = 0;
        for (b.form.blocks) |x| {
            if (r.tree.rpo_num[x] >= r.tree.rpo_num[m]) break;
            if (!r.tree.dominates(top, x)) continue;
            const end = b.f.terminator(x);
            // Who left the loop did not come here.
            if (end.op == .branch and b.form.has(end.rhs) and b.form.has(end.aux)) mask |= b.made(end.lhs);
        }
        return mask;
    }

    /// The instruction as a sum. Null where it is not one, and then its value stands for itself.
    fn add(b: *const Build, id: Id, x: ssa.Inst) ?Sum {
        const f = b.f;
        if (x.ty != .u64 and x.ty != .ptr) return null;
        switch (x.op) {
            .const_u64 => return .constant(x.constVal()),
            .add => return b.sum(x.lhs).plus(b.sum(x.rhs), 1),
            .sub => return b.sum(x.lhs).plus(b.sum(x.rhs), math.maxInt(u64)),
            .gep => return b.sum(x.lhs).plus(b.sum(x.rhs), x.aux),
            .mul => {
                if (b.constantOf(x.rhs)) |c| return Sum.constant(0).plus(b.sum(x.lhs), c);
                if (b.constantOf(x.lhs)) |c| return Sum.constant(0).plus(b.sum(x.rhs), c);
                return null;
            },
            .shl => {
                const c = b.constantOf(x.rhs) orelse return null;
                return if (c < 64) Sum.constant(0).plus(b.sum(x.lhs), @as(u64, 1) << @intCast(c)) else null;
            },
            .bit_and => {
                // It takes nothing away.
                const c = b.constantOf(x.rhs) orelse return null;
                return if (c & (c +% 1) == 0 and x.lhs < b.r.store.settled.len and b.r.store.settled[x.lhs].umax <= c)
                    b.sum(x.lhs)
                else
                    null;
            },
            .copy, .reinterpret => {
                const ty = f.insts.items(.ty)[x.lhs];
                return if (ty == .u64 or ty == .ptr) b.sum(x.lhs) else null;
            },
            .select => return if (b.sum(x.rhs).eql(b.sum(x.aux))) b.sum(x.rhs) else null,
            .phi => {
                const args = f.phiArgsOf(id);
                if (args.len == 0) return null;
                const first = b.sum(args[0].value);
                for (args[1..]) |arg| if (!b.sum(arg.value).eql(first)) return null;
                return first;
            },
            else => return null,
        }
    }

    fn constantOf(b: *const Build, v: Id) ?u64 {
        if (v >= b.r.store.settled.len) return null;
        return b.r.store.settled[v].single();
    }

    /// The same of a value from before the loop. It says how two of them differ.
    fn outer(b: *const Build, v: Id, left: u8) Sum {
        const x = b.f.insts.get(v);
        if (left == 0 or x.ty != .u64 and x.ty != .ptr) return .of(v);
        const minus = math.maxInt(u64);
        const s: ?Sum = switch (x.op) {
            .const_u64 => .constant(x.constVal()),
            .add => b.outer(x.lhs, left - 1).plus(b.outer(x.rhs, left - 1), 1),
            .sub => b.outer(x.lhs, left - 1).plus(b.outer(x.rhs, left - 1), minus),
            .gep => b.outer(x.lhs, left - 1).plus(b.outer(x.rhs, left - 1), x.aux),
            .mul => if (b.constantOf(x.rhs)) |c| Sum.constant(0).plus(b.outer(x.lhs, left - 1), c) else null,
            .shl => if (b.constantOf(x.rhs)) |c|
                if (c < 64) Sum.constant(0).plus(b.outer(x.lhs, left - 1), @as(u64, 1) << @intCast(c)) else null
            else
                null,
            .copy, .reinterpret => if (b.f.insts.items(.ty)[x.lhs] == .u64 or b.f.insts.items(.ty)[x.lhs] == .ptr)
                b.outer(x.lhs, left - 1)
            else
                null,
            else => null,
        };
        return s orelse .of(v);
    }

    // What the turns count

    fn count(b: *Build) !void {
        var out: ArrayList(Counter) = .empty;
        for (b.phis.items) |phi| {
            const ty = b.f.insts.items(.ty)[phi];
            if (ty != .u64 and ty != .ptr) continue;
            var step: ?Step = null;
            var from: ?Sum = null;
            var ways: usize = 0;
            const same = for (b.f.phiArgsOf(phi)) |arg| {
                if (b.r.tree.rpo_num[arg.block] == NONE) continue;
                if (!b.form.has(arg.block)) {
                    ways += 1;
                    from = b.sum(arg.value);
                    continue;
                }
                const next = b.sum(arg.value).plus(.of(phi), math.maxInt(u64)) orelse break false;
                const by: Step = .{ .at = next.at, .by = if (next.len == 1) next.parts[0] else null };
                if (next.len > 1 or next.len == 1 and b.inside(next.parts[0].value)) break false;
                if (step) |s| if (!s.eql(by)) break false;
                step = by;
            } else true;
            if (!same) continue;
            try out.append(b.r.a, .{ .phi = phi, .from = if (ways == 1) from.? else .of(phi), .step = step.? });
        }
        b.form.counters = out.items;
    }

    // What one turn gives to the next

    const Grown = struct { kind: ?Carried.Kind, sometimes: bool = false };

    fn carry(b: *Build) !void {
        var out: ArrayList(Carried) = .empty;
        phis: for (b.phis.items, 0..) |phi, k| {
            for (b.form.counters) |c| if (c.phi == phi) continue :phis;
            var all: ?Grown = null;
            for (b.f.phiArgsOf(phi)) |arg| {
                if (!b.form.has(arg.block)) continue;
                const one = try b.grows(phi, bit(k), arg.value);
                all = if (all) |x| either(x, one) else one;
            }
            const g = all.?;
            // Without a kind it is what it was, in every turn.
            try out.append(b.r.a, .{ .phi = phi, .kind = g.kind orelse .last, .sometimes = g.sometimes });
        }
        b.form.carried = out.items;
    }

    /// Two ways to the next turn. A null kind leaves the value as it is.
    fn either(x: Grown, y: Grown) Grown {
        const both = x.sometimes or y.sometimes;
        const p = x.kind orelse return .{ .kind = y.kind, .sometimes = both or y.kind != null };
        const q = y.kind orelse return .{ .kind = p, .sometimes = true };
        return .{ .kind = if (p == q) p else .chain, .sometimes = both };
    }

    /// What a turn does to `phi` to get to `v`.
    fn grows(b: *Build, phi: Id, mask: u64, v: Id) A.Error!Grown {
        if (v == phi) return .{ .kind = null };
        if (!b.inside(v) or b.made(v) & mask == 0) return .{ .kind = .last };
        const entry = try b.between.getOrPut(b.r.a, v);
        if (!entry.found_existing) entry.value_ptr.* = 0;
        entry.value_ptr.* |= mask;
        const x = b.f.insts.get(v);
        // All that is added, over several additions.
        const s = b.sum(v);
        if (s.share(phi) == 1) {
            for (s.list()) |p| {
                if (p.value != phi and b.inside(p.value) and b.made(p.value) & mask != 0) break;
            } else {
                try b.path(phi, mask, v);
                return .{ .kind = if (s.len == 1 and s.at == 0) null else .add };
            }
        }
        switch (x.op) {
            .copy, .reinterpret => return b.grows(phi, mask, x.lhs),
            .add, .mul, .bit_and, .bit_or, .bit_xor, .fadd => {
                const kind: Carried.Kind = switch (x.op) {
                    .add => .add,
                    .mul => .mul,
                    .bit_and => .bit_and,
                    .bit_or => .bit_or,
                    .bit_xor => .bit_xor,
                    .fadd => .ordered,
                    else => unreachable,
                };
                const left = b.inside(x.lhs) and b.made(x.lhs) & mask != 0;
                const right = b.inside(x.rhs) and b.made(x.rhs) & mask != 0;
                if (left and right) return .{ .kind = .chain };
                const before = try b.grows(phi, mask, if (left) x.lhs else x.rhs);
                return .{
                    .kind = if (before.kind == null or before.kind == kind) kind else .chain,
                    .sometimes = before.sometimes,
                };
            },
            .sub, .fsub => {
                if (b.inside(x.rhs) and b.made(x.rhs) & mask != 0) return .{ .kind = .chain };
                const kind: Carried.Kind = if (x.op == .sub) .add else .ordered;
                const before = try b.grows(phi, mask, x.lhs);
                return .{
                    .kind = if (before.kind == null or before.kind == kind) kind else .chain,
                    .sometimes = before.sometimes,
                };
            },
            .select => {
                if (b.inside(x.lhs) and b.made(x.lhs) & mask != 0) {
                    const end = b.extreme(phi, x) orelse return .{ .kind = .chain };
                    // The comparison is a part of it, and no other use of the value.
                    const seen = try b.between.getOrPut(b.r.a, x.lhs);
                    seen.value_ptr.* = mask | if (seen.found_existing) seen.value_ptr.* else 0;
                    return .{ .kind = end };
                }
                return either(try b.grows(phi, mask, x.rhs), try b.grows(phi, mask, x.aux));
            },
            .phi => {
                if (b.decides(b.r.store.home[v]) & mask != 0) return .{ .kind = .chain };
                var all: ?Grown = null;
                for (b.f.phiArgsOf(v)) |arg| {
                    const one = try b.grows(phi, mask, arg.value);
                    all = if (all) |y| either(y, one) else one;
                }
                return all orelse .{ .kind = .chain };
            },
            else => return .{ .kind = .chain },
        }
    }

    /// Marks the additions between `phi` and `v`.
    fn path(b: *Build, phi: Id, mask: u64, v: Id) A.Error!void {
        if (v == phi or !b.inside(v) or b.made(v) & mask == 0) return;
        const entry = try b.between.getOrPut(b.r.a, v);
        if (!entry.found_existing) entry.value_ptr.* = 0;
        entry.value_ptr.* |= mask;
        const x = b.f.insts.get(v);
        if (x.op == .phi) {
            if (b.r.store.home[v] == b.form.head) return;
            for (b.f.phiArgsOf(v)) |arg| try b.path(phi, mask, arg.value);
            return;
        }
        var inputs = b.f.operands(v);
        while (inputs.next()) |input| try b.path(phi, mask, input.value);
    }

    /// The smaller or the greater one of `phi` and something else.
    fn extreme(b: *const Build, phi: Id, x: ssa.Inst) ?Carried.Kind {
        const c = b.f.insts.get(x.lhs);
        if (c.op != .cmp_ult and c.op != .cmp_ule and c.op != .cmp_lt and c.op != .cmp_le) return null;
        if (x.rhs != phi and x.aux != phi) return null;
        const other = if (x.rhs == phi) x.aux else x.rhs;
        if (other == phi) return null;
        if (c.lhs == x.rhs and c.rhs == x.aux) return .least;
        if (c.lhs == x.aux and c.rhs == x.rhs) return .most;
        return null;
    }

    /// Puts what a counter is in turn `k` in its place, in all sums.
    fn settle(b: *Build) !void {
        var it = b.form.sums.iterator();
        while (it.next()) |entry| {
            if (!b.inside(entry.key_ptr.*)) continue;
            var s: Sum = .{ .at = entry.value_ptr.at };
            const whole = parts: for (entry.value_ptr.list()) |p| {
                for (b.form.counters) |c| {
                    if (c.phi == p.value) {
                        var from = c.from;
                        assert(from.turn.none());
                        from.turn = c.step;
                        s = s.plus(from, p.times) orelse break :parts false;
                        continue :parts;
                    }
                }
                s = s.plus(.of(p.value), p.times) orelse break :parts false;
            } else true;
            // Its own number stands for a value that no sum tells, and never for a counter: those have few parts.
            entry.value_ptr.* = if (whole) s else .of(entry.key_ptr.*);
        }
    }

    // Ways out

    fn leave(b: *Build) !void {
        var out: ArrayList(Exit) = .empty;
        for (b.form.blocks) |m| {
            const end = b.f.terminator(m);
            if (end.op != .branch or end.rhs == end.aux) {
                assert(b.form.has(end.aux));
                continue;
            }
            const stays = [2]bool{ b.form.has(end.aux), b.form.has(end.rhs) };
            if (stays[0] and stays[1]) continue;
            // One of both, or the block would lead nowhere in the loop.
            assert(stays[0] or stays[1]);
            const to = if (stays[1]) end.aux else end.rhs;
            try out.append(b.r.a, .{
                .from = m,
                .to = to,
                .cond = end.lhs,
                .stays = stays[1],
                .asks = b.asks(end.lhs, 8),
                .panics = b.stops(to, 4),
                .always = b.always(m),
            });
        }
        b.form.exits = out.items;
    }

    fn asks(b: *Build, cond: Id, left: u8) Exit.Asks {
        if (!b.inside(cond)) return .{ .count = true };
        const x = b.f.insts.get(cond);
        const s = &b.r.store;
        if (left != 0) switch (x.op) {
            .bit_and, .bit_or, .bit_xor => {
                const bits = s.settled[x.lhs].umax <= 1 and s.settled[x.rhs].umax <= 1;
                if (bits) return b.asks(x.lhs, left - 1).with(b.asks(x.rhs, left - 1));
            },
            .copy, .reinterpret => return b.asks(x.lhs, left - 1),
            .cmp_eq, .cmp_ne => {
                if (b.constantOf(x.rhs)) |c| if (c <= 1 and s.settled[x.lhs].umax <= 1) return b.asks(x.lhs, left - 1);
            },
            else => {},
        };
        if (x.op == .const_u64) return .{ .count = true };
        if (x.op.isCompare() and b.form.regular(b.r, b.sum(x.lhs)) and b.form.regular(b.r, b.sum(x.rhs))) {
            return .{ .count = true };
        }
        const mask = b.uncounted(b.made(cond));
        if (mask == 0) return .{ .data = true };
        if (b.overflows(x, mask)) return .{ .overflow = true };
        return .{ .carried = true };
    }

    /// Without the bits of counters.
    fn uncounted(b: *const Build, mask: u64) u64 {
        var left: u64 = 0;
        for (b.phis.items, 0..) |phi, k| {
            for (b.form.counters) |c| {
                if (c.phi == phi) break;
            } else left |= bit(k);
        }
        return mask & left;
    }

    /// Whether the condition is that a sum between two turns is no word any more.
    fn overflows(b: *Build, x: ssa.Inst, mask: u64) bool {
        const sum_: Id = if (b.r.store.overflow(x)) |t| t.of.result else no: {
            // `x + y < x`, or `x <= x + y` where the loop goes on.
            const all, const part = switch (x.op) {
                .cmp_ult => .{ x.lhs, x.rhs },
                .cmp_ule => .{ x.rhs, x.lhs },
                else => return false,
            };
            // In fewer bits both stand behind the same mask.
            const own = b.masked(all);
            const other = b.masked(part);
            const made_ = b.f.insts.get(own.of);
            if (made_.op != .add or made_.lhs != part and made_.rhs != part and
                (own.mask != other.mask or made_.lhs != other.of and made_.rhs != other.of)) return false;
            break :no own.of;
        };
        const own = b.between.get(sum_) orelse return false;
        if (own & mask == 0 or mask & ~own != 0) return false;
        for (b.phis.items, 0..) |phi, k| {
            if (own & mask & bit(k) != 0) {
                for (@constCast(b.form.carried)) |*c| {
                    if (c.phi == phi) {
                        if (c.kind != .add) return false;
                        c.checked = true;
                    }
                }
            }
        }
        return true;
    }

    fn masked(b: *const Build, v: Id) struct { of: Id, mask: u64 } {
        const x = b.f.insts.get(v);
        if (x.op == .bit_and) if (b.constantOf(x.rhs)) |c| if (c & (c +% 1) == 0) return .{ .of = x.lhs, .mask = c };
        return .{ .of = v, .mask = math.maxInt(u64) };
    }

    /// Whether every way from here ends the program, or what a pass or a callee calls rare.
    fn stops(b: *const Build, at: Block, left: u8) bool {
        if (b.f.isColdBlock(at, b.r.callees)) return true;
        const end = b.f.terminator(at);
        if (end.op == .trap) return true;
        if (left == 0 or end.op == .ret) return false;
        for (end.edges()) |to| if (to != NONE and !b.stops(to, left - 1)) return false;
        return true;
    }

    /// Finds the turns that read what the ones before made of a sum.
    fn runs(b: *Build) !void {
        var asked = AutoHashMapUnmanaged(Id, void).empty;
        for (b.form.exits) |e| try b.reach(&asked, e.cond);
        for (b.form.blocks) |m| {
            const info = b.f.blocks.items[m];
            for (info.inst_start + 1..info.inst_end) |i| {
                const id: Id = @intCast(i);
                const own = b.between.get(id) orelse 0;
                // A question of the way out is an `Exit`, and one inside of the loop is not.
                if (asked.contains(id)) continue;
                if (i + 1 == info.inst_end) {
                    const end = b.f.insts.get(i);
                    if (end.op != .branch or !b.form.has(end.rhs) or !b.form.has(end.aux)) continue;
                }
                var inputs = b.f.operands(id);
                while (inputs.next()) |input| {
                    if (input.value >= b.f.insts.len or !b.inside(input.value)) continue;
                    for (@constCast(b.form.carried)) |*c| {
                        const k = mem.findScalar(Id, b.phis.items, c.phi).?;
                        const source = input.value == c.phi or (b.between.get(input.value) orelse 0) & bit(k) != 0 or
                            asked.contains(input.value) and b.made(input.value) & bit(k) != 0;
                        if (!source or own & bit(k) != 0) continue;
                        // What the next turn starts with is no reading.
                        if (id == c.phi) continue;
                        c.running = true;
                    }
                }
            }
        }
    }

    fn reach(b: *const Build, asked: *AutoHashMapUnmanaged(Id, void), v: Id) A.Error!void {
        if (v >= b.f.insts.len or !b.inside(v) or b.uncounted(b.made(v)) == 0) return;
        if (b.between.contains(v) or mem.findScalar(Id, b.phis.items, v) != null) return;
        if ((try asked.getOrPut(b.r.a, v)).found_existing) return;
        var inputs = b.f.operands(v);
        while (inputs.next()) |input| try b.reach(asked, input.value);
    }

    // Memory

    fn touch(b: *Build) !void {
        var out: ArrayList(Access) = .empty;
        for (b.form.blocks) |m| {
            const info = b.f.blocks.items[m];
            for (info.inst_start + 1..info.inst_end) |i| {
                const x = b.f.insts.get(i);
                const width = x.op.accessWidth();
                if (width == 0) continue;
                if (out.items.len == most_accesses) return b.refuse(.accesses, @intCast(i));
                const write = x.op.isStore();
                var place = b.sum(x.lhs);
                place.at +%= if (write) x.aux else x.rhs;
                const from = b.object(place);
                const near = b.room(place, width);
                const below = if (near == null) b.under(place, m) else null;
                const how: Access.How = if (!b.form.regular(b.r, place))
                    (if (from != NONE or near != null or below != null) .scattered else .chased)
                else if (place.turn.none()) .fixed else if (place.turn.by != null) .strided else .steps;
                try out.append(b.r.a, .{
                    .inst = @intCast(i),
                    .block = m,
                    .width = width,
                    .write = write,
                    .always = b.always(m),
                    .object = from,
                    .place = place,
                    .how = how,
                    .reach = if (how == .scattered) near else null,
                    .below = if (how == .scattered) below else null,
                });
            }
        }
        b.form.accesses = out.items;
    }

    /// The one part of an address that is an address itself.
    fn object(b: *const Build, place: Sum) Id {
        var found: Id = NONE;
        for (place.list()) |p| {
            if (p.times != 1 or
                b.inside(p.value) and b.f.insts.items(.op)[p.value] != .stack_alloc or
                !b.address(p.value))
            {
                continue;
            }
            if (found != NONE) return NONE;
            found = p.value;
        }
        return found;
    }

    fn address(b: *const Build, v: Id) bool {
        const from = memory.Place.of(b.f, v, true).from;
        return switch (b.f.insts.items(.op)[from]) {
            .stack_alloc, .str_ptr, .global_addr => true,
            .param => memory.Access.isPointer(b.f, from),
            else => b.f.insts.items(.ty)[v] == .ptr or b.f.insts.items(.ty)[from] == .ptr or b.f.borrow(from) != null,
        };
    }

    /// What the index is below, if a question on the way to `at` has compared it: the only part that the turn makes.
    fn under(b: *const Build, place: Sum, at: Block) ?Id {
        if (!place.turn.none()) return null;
        var index: ?Part = null;
        for (place.list()) |p| {
            if (b.form.fixed(b.r, p.value)) continue;
            if (index != null or p.times > 1 << 16) return null;
            index = p;
        }
        const p = index orelse return null;
        for (b.form.exits) |e| {
            const c = b.f.insts.get(e.cond);
            // Whoever stayed in the loop came by.
            const on = if (e.stays) b.f.terminator(e.from).rhs else b.f.terminator(e.from).aux;
            if (b.f.predsOf(on).len != 1 or !b.r.tree.dominates(on, at)) continue;
            const less, const more = switch (c.op) {
                .cmp_ult => if (e.stays) .{ c.lhs, c.rhs } else continue,
                .cmp_ule => if (e.stays) continue else .{ c.rhs, c.lhs },
                else => continue,
            };
            if (b.inside(more) or !b.sum(less).eql(.of(p.value))) continue;
            return more;
        }
        return null;
    }

    /// How many bytes an index can reach that is made in the turn.
    fn room(b: *const Build, place: Sum, width: u8) ?u64 {
        if (!place.turn.none()) return null;
        var most: u128 = width;
        for (place.list()) |p| {
            if (b.form.fixed(b.r, p.value)) continue;
            const r = b.r.store.settled[p.value];
            if (p.times > 1 << 16) return null;
            most += @as(u128, r.umax) * p.times;
        }
        return if (most <= 1 << 24) @intCast(most) else null;
    }

    fn compare(b: *Build) !void {
        var out: ArrayList(Pair) = .empty;
        for (b.form.accesses, 0..) |*w, i| {
            if (!w.write) continue;
            for (b.form.accesses, 0..) |*o, k| {
                // Of two writes the pair is looked at once, from both sides.
                if (o.write and k < i) continue;
                try out.append(b.r.a, b.pair(w, o, @intCast(i), @intCast(k)));
            }
        }
        b.form.pairs = out.items;
    }

    fn pair(b: *const Build, w: *const Access, o: *const Access, i: u32, k: u32) Pair {
        var p: Pair = .{ .write = i, .other = k, .how = .unknown };
        const steps = w.how == .fixed or w.how == .steps;
        if (steps and (o.how == .fixed or o.how == .steps) and w.place.turn.eql(o.place.turn)) {
            if (w.place.less(o.place)) |d| {
                const there = again(d, w.stride(), w.width, o.width);
                const back = if (o.write and i != k) again(-%d, w.stride(), o.width, w.width) else null;
                const first = if (there) |x| if (back) |y| @min(x, y) else x else back;
                p.how = if (first == null) .apart else .later;
                p.turns = first orelse 0;
                // The accesses stand in the order of the turn, where one comes behind the other at all.
                p.within = !o.write and k > i and meets(d, w.width, o.width);
                return p;
            }
        }
        const wx = b.accessOf(w);
        const ox = b.accessOf(o);
        if (!memory.Private.sameRoot(b.f, wx.origin.from, ox.origin.from) and
            ((wx.base != .unknown and b.r.private.alone(b.f, wx)) or
                (ox.base != .unknown and b.r.private.alone(b.f, ox))))
        {
            p.how = .apart;
            return p;
        }
        if (w.object != NONE and o.object != NONE and w.object != o.object) {
            const x = memory.Access.init(b.f, w.object, 0, 1);
            const y = memory.Access.init(b.f, o.object, 0, 1);
            // Two places in one object, so far apart as nobody asked: the bytes may still meet.
            const one = x.origin.from == y.origin.from;
            if (!one and !x.overlaps(y, b.f)) {
                p.how = .apart;
                return p;
            }
        }
        // Without an object it is still a stretch of memory with two ends.
        if (bounded(w) and bounded(o)) p.how = .ask;
        return p;
    }

    fn accessOf(b: *const Build, acc: *const Access) memory.Access {
        const x = b.f.insts.get(acc.inst);
        const off = if (acc.write) x.aux else x.rhs;
        return memory.Access.init(b.f, x.lhs, off, acc.width);
    }

    /// The bytes that the whole loop touches lie between two ends that are known before it.
    fn bounded(x: *const Access) bool {
        return switch (x.how) {
            .fixed, .steps, .strided => true,
            .scattered => x.reach != null or x.below != null,
            .chased => false,
        };
    }

    /// In how many turns the bytes of a write are touched by the other access, which starts `d` below it.
    fn again(d: i64, stride: i64, w: u8, o: u8) ?u32 {
        if (stride == 0) return if (meets(d, w, o)) 1 else null;
        const width: i128 = @as(i128, w) + o;
        const size: i128 = @intCast(@abs(@as(i128, stride)));
        const far: i128 = @divTrunc(@as(i128, d), stride);
        var t: i128 = @max(1, far - @divTrunc(width, size) - 1);
        const end = @max(1, far + @divTrunc(width, size) + 1);
        while (t <= end) : (t += 1) {
            const now = @as(i128, d) - stride * t;
            if (meets(now, w, o)) return @intCast(@min(t, math.maxInt(u32)));
        }
        return null;
    }

    fn meets(d: i128, w: u8, o: u8) bool {
        return d < o and d > -@as(i128, w);
    }
};
