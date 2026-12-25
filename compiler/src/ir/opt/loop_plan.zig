//! In which other way the turns of a loop can run, and what that costs. It asks the form (`loop_form.zig`) and changes
//! nothing.
//!
//! The rule that every way keeps: a group of turns first computes, and writes nothing. Then one branch asks whether any
//! of these turns might have left the loop. If none would, the group writes. If one might, its results are thrown away,
//! the old loop runs these turns one by one, and gives control back. So a wrong "might" costs time and nothing else,
//! and the old loop is the one that leaves, at the turn and in the order that the program says.
//!
//! What a group reads before its branch may be more than the loop would have read: the reads that a question needs
//! which is not only about counters. All others wait behind the branch, where every turn is known to happen.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const loop_form = @import("loop_form.zig");
const Wanted = @import("wanted.zig").Wanted;
const Form = loop_form.Form;
const Reader = loop_form.Reader;
const Access = loop_form.Access;
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;

pub const Way = enum {
    /// Nothing but one turn after the other.
    none,
    /// Several turns in scalar registers, with one branch for all their questions.
    beside,
    /// Several turns in the lanes of vectors.
    lanes,
    /// The program has written it with vectors.
    already,
};

pub const Why = enum {
    /// The form refused the loop.
    form,
    /// It has no way out.
    endless,
    /// A write may change what a later turn of the group reads, and nothing tells.
    write_unknown,
    /// The next turn, or the same one, reads what a turn has written.
    write_read,
    /// A question needs a read that may not be allowed when a turn before has left.
    reads_ahead,
    // From here on only lanes are impossible.
    /// Each turn needs all that the one before did.
    chain,
    /// Whether it goes on depends on what the turns before made.
    leaves_by_carried,
    /// An index moves only in some turns.
    packs,
    /// There is no such operation on lanes.
    no_lane,
    /// Lanes would read in all turns what is read in some, and it may not be there.
    reads_sometimes,

    fn both(w: Why) bool {
        return @backingInt(w) < @backingInt(Why.chain);
    }
};

/// What an emitter has to know for it, besides reading, computing and writing in lanes.
pub const Needs = packed struct {
    /// One question before the loop.
    ask: bool = false,
    /// It leaves when something is found, and not only at the end or in a panic.
    search: bool = false,
    /// A question about what was read or a sum, which a panic follows.
    check: bool = false,
    /// It reads bytes in the same page as one that is there, which may not be the program's.
    ahead: bool = false,
    /// Some turns do something else.
    masks: bool = false,
    /// A sum over the turns.
    sum: bool = false,
    /// The sum so far, in every turn.
    scan: bool = false,
    /// A small table by an index that the turn computes.
    table: bool = false,
    /// Reads or writes at such an index, one by one.
    scatter: bool = false,
    /// Every second element, or backwards.
    strided: bool = false,
    /// Floats in the order of the program.
    ordered: bool = false,
};

pub const Plan = struct {
    way: Way = .none,
    why: ?Why = null,
    at: Id = NONE,
    needs: Needs = .{},
    /// Turns of one group.
    turns: u32 = 1,
    /// Of so many turns, in twelfths of a cycle.
    old: u64 = 0,
    new: u64 = 0,

    pub fn pays(p: Plan) bool {
        return p.new * 10 < p.old * 9;
    }
};

/// Twelfths of a cycle that an instruction takes from a machine which starts six words, four vectors, three reads and
/// two writes or branches in each. A guess to sort loops by. What is emitted is decided by measured cycles.
const price = struct {
    const word = 2;
    const vector = 3;
    const read = 4;
    const write = 6;
    const branch = 6;
    const product = 6;
    const quotient = 24;
    /// A question about a vector, in a word and with its branch.
    const question = 15;
    const control = 8;
};

pub fn of(r: *Reader, form: *const Form, wanted: *const Wanted) !Plan {
    var b: Build = .{ .r = r, .f = r.f, .form = form, .wanted = wanted };
    if (form.refused != null) return .{ .why = .form, .at = form.refused.?.at };
    if (form.vectors) return .{ .way = .already };
    try b.latency();
    b.plan.old = @max(b.turn(), b.longest);
    if (try b.blocked()) |no| {
        b.plan.why = no.why;
        b.plan.at = no.at;
        if (no.why.both()) {
            // It says more of the loop, where both stand against lanes.
            for (form.carried) |c| {
                if (c.kind == .chain) {
                    b.plan.why = .chain;
                    b.plan.at = c.phi;
                }
            }
            return b.plan;
        }
        b.beside();
        return b.plan;
    }
    b.plan.way = .lanes;
    return b.plan;
}

const No = struct { why: Why, at: Id };

const Build = struct {
    r: *Reader,
    f: *const F,
    form: *const Form,
    wanted: *const Wanted,
    plan: Plan = .{},
    /// The longest way through a turn from a phi to what the next turn starts with, in twelfths of a cycle.
    longest: u64 = 0,
    /// What lanes compute.
    needed: std.AutoArrayHashMapUnmanaged(Id, void) = .empty,

    fn inside(b: *const Build, v: Id) bool {
        return v < b.f.insts.len and b.form.has(b.r.store.home[v]);
    }

    fn sum(b: *const Build, v: Id) loop_form.Sum {
        return b.form.sums.get(v) orelse .of(v);
    }

    /// It moves by the same step in each turn, so nobody computes it.
    fn regular(b: *const Build, v: Id) bool {
        return !b.inside(v) or b.form.regular(b.r, b.sum(v));
    }

    // One turn as it is

    fn turn(b: *const Build) u64 {
        var all: u64 = 0;
        for (b.form.blocks) |m| {
            const info = b.f.blocks.items[m];
            var here: u64 = 0;
            for (info.inst_start + 1..info.inst_end) |i| here += scalar(b.f.insts.get(i));
            const every = for (b.f.predsOf(b.form.head)) |p| {
                if (b.form.has(p) and !b.r.tree.dominates(m, p)) break false;
            } else true;
            all += if (every) here else here / 2;
        }
        return all;
    }

    fn scalar(x: ssa.Inst) u64 {
        return switch (x.op) {
            .const_u64, .phi, .nop, .copy, .reinterpret, .jump => 0,
            // It goes into the instruction that reads there.
            .gep => 1,
            .branch => price.branch,
            // It goes into the branch.
            .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => 1,
            .mul, .umulh, .smulh => price.product,
            .udiv, .sdiv, .urem, .fdiv, .fsqrt => price.quotient,
            else => if (x.op.isLoad()) price.read else if (x.op.isStore()) price.write else price.word,
        };
    }

    fn waits(x: ssa.Inst) u64 {
        return 12 * @as(u64, switch (x.op) {
            .const_u64, .phi, .nop, .copy, .reinterpret, .jump, .gep => 0,
            .mul, .umulh, .smulh, .fadd, .fsub, .fmul => 3,
            .udiv, .sdiv, .urem, .fdiv, .fsqrt => 8,
            else => if (x.op.isLoad()) 3 else 1,
        });
    }

    fn latency(b: *Build) !void {
        for (b.form.carried) |c| {
            var far: std.AutoHashMapUnmanaged(Id, u64) = .empty;
            try far.put(b.r.a, c.phi, 0);
            for (b.form.blocks) |m| {
                const info = b.f.blocks.items[m];
                for (info.inst_start + 1..info.inst_end - 1) |i| {
                    const id: Id = @intCast(i);
                    if (id == c.phi or m == b.form.head and b.f.insts.items(.op)[i] == .phi) continue;
                    var most: ?u64 = null;
                    var inputs = b.f.operands(id);
                    while (inputs.next()) |input| {
                        if (far.get(input.value)) |d| {
                            most = @max(most orelse 0, d);
                        }
                    }
                    if (most) |d| try far.put(b.r.a, id, d + waits(b.f.insts.get(i)));
                }
            }
            for (b.f.phiArgsOf(c.phi)) |arg| {
                if (b.form.has(arg.block)) {
                    b.longest = @max(b.longest, far.get(arg.value) orelse 0);
                }
            }
        }
    }

    fn beside(b: *Build) void {
        const n = 4;
        const one = b.plan.old;
        var saved: u64 = 0;
        for (b.form.exits) |e| saved += if (e.asks.onlyCount()) price.branch else price.branch - price.word;
        const work = b.turn();
        b.plan.way = .beside;
        b.plan.turns = n;
        b.plan.old = one * n;
        // The long way through a turn stays as long as it is.
        b.plan.new = @max(b.longest * n, (work -| saved) * n + price.branch + price.control);
    }

    // What stands against it

    fn blocked(b: *Build) !?No {
        const form = b.form;
        if (form.exits.len == 0) return .{ .why = .endless, .at = NONE };
        for (form.pairs) |p| switch (p.how) {
            .apart => if (p.within) return .{ .why = .write_read, .at = form.accesses[p.other].inst },
            .ask => b.plan.needs.ask = true,
            .unknown => return .{ .why = .write_unknown, .at = form.accesses[p.write].inst },
            .later => if (!form.accesses[p.other].write and (p.turns < 2 or p.within))
                return .{ .why = .write_read, .at = form.accesses[p.other].inst },
        };
        var late: ?No = null;
        for (form.exits) |e| {
            if (e.asks.onlyCount()) continue;
            if (e.panics) b.plan.needs.check = true else b.plan.needs.search = true;
            if (e.asks.carried and late == null) late = .{ .why = .leaves_by_carried, .at = e.cond };
            try b.need(e.cond, true);
        }
        // Only the questions have been asked for by now.
        for (form.accesses) |*x| {
            if (x.write or !b.needed.contains(x.inst)) continue;
            if (!b.ahead(x)) return .{ .why = .reads_ahead, .at = x.inst };
        }
        for (form.carried) |c| switch (c.kind) {
            .chain => return .{ .why = .chain, .at = c.phi },
            .ordered => {
                b.plan.needs.ordered = true;
                if (c.running) return .{ .why = .chain, .at = c.phi };
            },
            .last => {},
            .add => if (c.running) {
                b.plan.needs.scan = true;
                for (form.accesses) |*x| {
                    for (x.place.list()) |p| if (p.value == c.phi) return .{ .why = .packs, .at = c.phi };
                }
            } else {
                b.plan.needs.sum = true;
            },
            else => {
                if (c.running) return .{ .why = .chain, .at = c.phi };
                b.plan.needs.sum = true;
            },
        };
        if (late) |no| return no;
        for (form.carried) |c| for (b.f.phiArgsOf(c.phi)) |arg| if (form.has(arg.block)) try b.need(arg.value, false);
        for (form.accesses) |*x| {
            if (!x.write) continue;
            try b.need(b.f.insts.items(.rhs)[x.inst], false);
            if (x.how == .scattered) try b.need(b.f.insts.items(.lhs)[x.inst], false);
        }
        if (form.forks != 0) {
            b.plan.needs.masks = true;
            for (form.blocks) |m| {
                const end = b.f.terminator(m);
                if (end.op == .branch and form.has(end.rhs) and form.has(end.aux)) try b.need(end.lhs, false);
            }
        }
        return b.lanes();
    }

    /// Adds what computes `v`. What the first turn starts with is no work of a turn. `around` also follows a phi of the
    /// head to the turn before.
    fn need(b: *Build, v: Id, around: bool) A.Error!void {
        if (!b.inside(v) or b.regular(v)) return;
        if ((try b.needed.getOrPut(b.r.a, v)).found_existing) return;
        const x = b.f.insts.get(v);
        if (x.op == .phi) {
            const head = b.r.store.home[v] == b.form.head;
            for (b.f.phiArgsOf(v)) |arg| if (!head or around and b.form.has(arg.block)) try b.need(arg.value, around);
            if (head) return;
            // Which way control came.
            for (b.form.blocks) |m| {
                const end = b.f.terminator(m);
                if (end.op == .branch and b.form.has(end.rhs) and b.form.has(end.aux)) try b.need(end.lhs, around);
            }
            return;
        }
        var inputs = b.f.operands(v);
        while (inputs.next()) |input| try b.need(input.value, around);
    }

    /// Whether the read is allowed in a turn that the loop may not come to.
    fn ahead(b: *Build, x: *const Access) bool {
        switch (x.how) {
            // The first turn has read the same.
            .fixed => return x.always,
            .steps => {
                b.plan.needs.ahead = true;
                return @abs(x.stride()) <= 16;
            },
            .scattered => {
                // Of a constant of the program all is there.
                if (x.object == NONE or b.f.insts.items(.op)[x.object] != .str_ptr) return false;
                const reach = x.reach orelse return false;
                return reach <= b.f.insts.items(.rhs)[x.object];
            },
            .strided, .chased => return false,
        }
    }

    // Lanes

    fn bits(b: *const Build, v: Id) u32 {
        const ty = b.f.insts.items(.ty)[v];
        if (ty != .u64 and ty != .ptr and ty != .i1) return @max(8, @min(64, 8 * @as(u32, ty.byteWidth())));
        const s = b.r.store.settled[v];
        const high = 64 - @clz(@min(s.umax, b.wanted.bits[v]));
        const most: i64 = @max(s.smax, 0);
        const signed: u32 = if (s.smin < 0)
            65 - @min(@clz(~@as(u64, @bitCast(s.smin))), @clz(@as(u64, @bitCast(most))))
        else
            64;
        return width(@min(@as(u32, high), signed));
    }

    fn width(n: u32) u32 {
        return if (n <= 8) 8 else if (n <= 16) 16 else if (n <= 32) 32 else 64;
    }

    /// What of the instruction decides how wide its lanes are.
    fn lane(b: *const Build, v: Id) u32 {
        const x = b.f.insts.get(v);
        if (x.op.isLoad()) return 8 * @as(u32, x.op.accessWidth());
        var most = if (x.op.isCompare()) 8 else b.bits(v);
        if (x.op == .phi or x.op == .select) return most;
        var inputs = b.f.operands(v);
        while (inputs.next()) |input| {
            const op = b.f.insts.items(.op)[input.value];
            // A count of a shift, a constant that fits and a mask bring no width of their own.
            if ((x.op == .shl or x.op == .lsr or x.op == .asr) and input.kind == .rhs) continue;
            if (x.op == .bit_and and op == .const_u64) continue;
            if (x.op == .add or
                x.op == .sub or
                x.op == .mul or
                x.op == .bit_and or
                x.op == .bit_or or
                x.op == .bit_xor or
                x.op == .shl)
            {
                continue;
            }
            most = @max(most, b.bits(input.value));
        }
        return most;
    }

    fn lanes(b: *Build) !?No {
        const form = b.form;
        var least: u32 = 64;
        for (b.needed.keys()) |v| {
            if (b.f.insts.items(.op)[v] != .phi) least = @min(least, b.lane(v));
        }
        for (form.accesses) |*x| {
            if (x.write) {
                least = @min(least, 8 * @as(u32, x.width));
            }
        }
        var n = @max(4, 128 / least);
        for (form.pairs) |p| {
            if (p.how == .later and !form.accesses[p.other].write) {
                n = @min(n, p.turns);
            }
        }
        b.plan.turns = n;
        var all: u64 = price.control;
        for (b.needed.keys()) |v| all += (try b.compute(v, n)) orelse return .{ .why = .no_lane, .at = v };
        for (form.accesses) |*x| {
            if (!x.write) {
                if (b.needed.contains(x.inst) and !x.always) {
                    if (!b.ahead(x)) return .{ .why = .reads_sometimes, .at = x.inst };
                }
                continue;
            }
            const regs = registers(n, 8 * @as(u32, x.width));
            all += switch (x.how) {
                .fixed => price.write,
                .steps => if (x.stride() == x.width) price.write * regs else strided: {
                    b.plan.needs.strided = true;
                    break :strided if (@abs(x.stride()) <= 4 * @as(u64, x.width))
                        2 * price.write * regs
                    else
                        (price.write + price.vector) * n;
                },
                .strided, .scattered, .chased => apart: {
                    b.plan.needs.scatter = true;
                    break :apart (price.write + price.vector) * n;
                },
            };
            // What is there stays, in the turns that do not write.
            if (!x.always) all += (price.read + price.vector) * regs;
        }
        for (form.carried) |c| {
            const wide = b.bits(c.phi);
            var narrow: u32 = 64;
            for (b.f.phiArgsOf(c.phi)) |arg| {
                if (form.has(arg.block) and b.inside(arg.value)) {
                    const x = b.f.insts.get(arg.value);
                    if (x.op == .add or x.op == .bit_or or x.op == .bit_and or x.op == .bit_xor) {
                        for ([_]Id{ x.lhs, x.rhs }) |v| {
                            if (v != c.phi and b.inside(v)) narrow = @min(narrow, b.bits(v));
                        }
                    }
                }
            }
            all += switch (c.kind) {
                .last => price.vector,
                .ordered => @as(u64, 36) * n,
                .add => if (c.running)
                    @as(u64, 6) * std.math.log2_int(u32, @max(2, 128 / wide)) * registers(n, wide)
                else
                    9 * registers(n, narrow) + price.vector,
                else => price.vector * registers(n, wide),
            };
        }
        for (form.exits) |e| {
            if (!e.asks.onlyCount()) {
                all += price.question;
            }
        }
        b.plan.old *= n;
        b.plan.new = all;
        return null;
    }

    fn registers(n: u32, w: u32) u64 {
        return @max(1, n * w / 128);
    }

    /// The price of the instruction for `n` turns, with what makes its operands as wide as it. Null when lanes cannot
    /// do it.
    fn compute(b: *Build, v: Id, n: u32) !?u64 {
        const x = b.f.insts.get(v);
        const w = b.lane(v);
        const regs = registers(n, w);
        // Sums are paid for where they are carried.
        if (x.op == .phi and b.r.store.home[v] == b.form.head) return 0;
        if (x.op.isLoad()) {
            const a = for (b.form.accesses) |*a| {
                if (a.inst == v) break a;
            } else unreachable;
            switch (a.how) {
                .fixed => return price.vector,
                .steps => {
                    if (a.stride() == a.width) return price.read * regs;
                    b.plan.needs.strided = true;
                    return if (@abs(a.stride()) <= 4 * @as(u64, a.width))
                        2 * price.read * regs
                    else
                        @as(u64, price.read + price.vector) * n;
                },
                .scattered => if (a.width == 1) if (a.reach) |reach| if (reach <= 256) {
                    b.plan.needs.table = true;
                    return if (reach <= 64) 2 * price.vector * regs else 8 * price.vector * regs;
                },
                .strided, .chased => {},
            }
            b.plan.needs.scatter = true;
            return @as(u64, price.read + 2 * price.vector) * n;
        }
        var wider: u64 = 0;
        var inputs = b.f.operands(v);
        while (inputs.next()) |input| {
            if (!b.inside(input.value) or b.f.insts.items(.op)[input.value] == .const_u64) continue;
            // The number of a turn, as words.
            if (b.regular(input.value)) {
                wider += price.vector * regs;
            } else if (b.lane(input.value) < w) {
                wider += price.vector * regs;
            }
        }
        const one: u64 = switch (x.op) {
            .const_u64, .copy, .reinterpret => return 0,
            .add,
            .sub,
            .bit_and,
            .bit_or,
            .bit_xor,
            .shl,
            .lsr,
            .asr,
            .ror,
            .ror32,
            .select,
            .phi,
            .gep,
            => price.vector,
            .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => price.vector,
            .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => price.vector,
            .fadd,
            .fsub,
            .fmul,
            .fneg,
            .u64_to_f64,
            .i64_to_f64,
            .f64_to_u64,
            .f64_to_i64,
            .float_resize,
            => price.vector,
            .fdiv, .fsqrt => 4 * price.vector,
            .mul => if (w == 64) 5 * price.vector else price.vector,
            .adds_c, .subs_b => 2 * price.vector,
            else => return null,
        };
        return one * regs + wider;
    }
};
