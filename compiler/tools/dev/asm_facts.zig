//! What a loop or a function does in one turn, as facts that a reader can act on: how far it gets, how wide, and which
//! of its instructions do no work that the program asked for. Each fact keeps its instructions, which are the proof,
//! and asm_cost.zig says what the turn would cost without them.
const std = @import("std");
const arm = @import("asm_arm64.zig");
const cost = @import("asm_cost.zig");
const flow = @import("asm_flow.zig");
const S = []const u8;
const Allocator = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Function = flow.Function;
const Insn = arm.Insn;
const Program = flow.Program;
const Reg = arm.Reg;
const Regs = arm.Regs;
const assert = std.debug.assert;
const mem = std.mem;
const testing = std.testing;
const enums = std.enums;

/// Work that could go away without changing the answer, by what to do about it.
pub const Waste = enum {
    bounds_check,
    overflow_check,
    /// Of a divisor, a null or anything else that ends the program.
    other_check,
    /// Values kept in memory that a register had no room for.
    stack,
    /// A constant made again in each turn.
    constant,
    /// A load of a place that nothing in the loop writes, from the same address in each turn.
    same_load,
    /// A condition turned into 0 or 1, and that compared with 0.
    condition,
    /// Its result is never read.
    dead,
    move,

    pub fn text(waste: Waste) S {
        return switch (waste) {
            .bounds_check => "bounds checks",
            .overflow_check => "overflow checks",
            .other_check => "other checks that end the program",
            .stack => "values kept on the stack",
            .constant => "constants made again in each turn",
            .same_load => "loads of an unchanged place",
            .condition => "conditions made into 0 or 1 and compared again",
            .dead => "instructions whose result nothing reads",
            .move => "moves between registers",
        };
    }
};

pub const Count = enum { load, store, check, stack, call, divide, select, branch, vector, float, multiply };
pub const Counts = enums.EnumArray(Count, f32);

/// How far a pointer or an index moves in one turn.
pub const Stream = struct {
    /// Bytes in a turn.
    stride: u32,
    /// Bytes in one access.
    each: u8,
    stores: bool,
    /// The first instruction that uses it.
    at: u32,
};

pub const Facts = struct {
    function: u32,
    loop: ?u32,
    shares: cost.Shares,
    turn: cost.Estimate,
    /// How often in one turn, by the likely ways through it.
    counts: Counts,
    /// What it reads or writes from one end to the other, the longest first.
    streams: []const Stream,
    /// Bytes in one element of its vectors, 0 without vector work, and bytes that one vector instruction handles.
    lane: u8,
    width: u8,
    /// Instructions of the whole program, by kind of waste.
    waste: enums.EnumArray(Waste, []const u32),
    /// How many of them run in a turn.
    wasted: enums.EnumArray(Waste, f32),
    divides_by: ?u64,

    /// Bytes of the longest stream that one turn gets through. A loop that only counts has none.
    pub fn step(facts: Facts) ?Stream {
        return if (facts.streams.len > 0) facts.streams[0] else null;
    }

    pub fn items(facts: Facts, item_bytes: u32) f32 {
        const stream = facts.step() orelse return 1;
        return @as(f32, @floatFromInt(stream.stride)) / @as(f32, @floatFromInt(item_bytes));
    }

    /// What a turn costs without these instructions.
    pub fn without(facts: Facts, a: Allocator, p: *const Program, gone: []const u32) !cost.Estimate {
        const function = p.functions[facts.function];
        var skip: std.DynamicBitSetUnmanaged = try .initEmpty(a, function.end - function.first);
        for (gone) |i| skip.set(i - function.first);
        return cost.estimate(a, p, function, facts.shares, &skip);
    }

    /// How many instructions of a turn are of this waste.
    pub fn runs(facts: Facts, waste: Waste) f32 {
        return facts.wasted.get(waste);
    }

    pub fn headOf(facts: Facts, p: *const Program) u32 {
        const function = p.functions[facts.function];
        const loop = facts.loop orelse return function.first;
        return function.blocks[function.loops[loop].head].first;
    }
};

/// Items that one turn of the loop handles, 1 where it does not walk over memory.
pub fn itemsOf(a: Allocator, p: *const Program, function: Function, loop: u32) !f64 {
    const shares = try cost.sharesOf(a, function, loop, null);
    const streams = try streamsOf(a, p, function, shares);
    if (streams.len == 0) return 1;
    var lane: u8 = 0;
    for (shares.path) |block| {
        for (p.body(function.blocks[block])) |insn| {
            if (worksOnVectors(insn) and !isBitwise(insn)) lane = if (lane == 0) insn.lane else @min(lane, insn.lane);
        }
    }
    const each = if (lane == 0) streams[0].each else lane;
    return @max(1, @as(f64, @floatFromInt(streams[0].stride)) / @as(f64, @floatFromInt(@max(1, each))));
}

pub const Live = struct {
    /// Registers that something reads after each block.
    out: []const Regs,

    pub fn init(a: Allocator, p: *const Program, function: Function) !Live {
        const n = function.blocks.len;
        const out = try a.alloc(Regs, n);
        const in = try a.alloc(Regs, n);
        @memset(out, .empty);
        @memset(in, .empty);
        var changed = true;
        // Sets only grow, and each has 65 bits.
        while (changed) {
            changed = false;
            var i = n;
            while (i > 0) {
                i -= 1;
                const block = function.blocks[i];
                var after: Regs = if (block.next.len == 0) leaving(p, function, block) else .empty;
                for (block.next) |to| after.setUnion(in[to]);
                out[i] = after;
                var k = block.end;
                while (k > block.first) {
                    k -= 1;
                    before(&after, p.insns[k], p, function);
                }
                if (after.eql(in[i])) continue;
                in[i] = after;
                changed = true;
            }
        }
        return .{ .out = out };
    }

    /// Of `after`, what is read once this instruction has not run yet.
    fn before(after: *Regs, insn: Insn, p: *const Program, function: Function) void {
        if (insn.kind == .call or insn.kind == .call_register or leaves(p, function, insn)) {
            after.setUnion(all_registers);
        }
        after.setIntersection(insn.writes.complement());
        after.setUnion(insn.reads);
    }

    /// A callee may read any register but the flags: its arguments are not known.
    const all_registers = registers: {
        var set: Regs = .full;
        set.unset(arm.flags);
        break :registers set;
    };

    fn leaves(p: *const Program, function: Function, insn: Insn) bool {
        if (insn.kind == .jump_register) return true;
        if (insn.kind != .jump) return false;
        return insn.target < p.insns[function.first].addr or insn.target > p.insns[function.end - 1].addr;
    }

    fn leaving(p: *const Program, function: Function, block: flow.Block) Regs {
        const last = p.insns[block.end - 1];
        if (last.kind == .trap) return .empty;
        _ = function;
        return all_registers;
    }
};

pub fn factsOf(a: Allocator, p: *const Program, index: u32, loop: ?u32, seen: ?[]const f32) !Facts {
    const function = p.functions[index];
    const shares = try cost.sharesOf(a, function, loop, seen);
    var facts: Facts = .{
        .function = index,
        .loop = loop,
        .shares = shares,
        .turn = try cost.estimate(a, p, function, shares, null),
        .counts = .initFill(0),
        .streams = if (loop != null) try streamsOf(a, p, function, shares) else &.{},
        .lane = 0,
        .width = 0,
        .waste = .initFill(&.{}),
        .wasted = .initFill(0),
        .divides_by = null,
    };
    for (shares.blocks, shares.share) |block, share| {
        for (p.body(function.blocks[block])) |insn| {
            count(&facts.counts, insn, share);
            if (!worksOnVectors(insn)) continue;
            facts.width = 16;
            // Bits have no size of item.
            if (isBitwise(insn)) continue;
            facts.lane = if (facts.lane == 0) insn.lane else @min(facts.lane, insn.lane);
        }
    }
    var finder: Finder = .{ .a = a, .p = p, .function = function, .facts = &facts, .live = try .init(a, p, function) };
    try finder.run();
    facts.counts.set(.check, finder.checks);
    return facts;
}

fn count(counts: *Counts, insn: Insn, share: f32) void {
    const kinds = [_]struct { Count, bool }{
        .{ .load, insn.kind == .load and !onStack(insn) },
        .{ .store, insn.kind == .store and !onStack(insn) },
        .{ .stack, onStack(insn) },
        .{ .call, insn.kind == .call or insn.kind == .call_register },
        .{ .divide, insn.cost.unit == .divide or insn.cost.unit == .float_divide },
        .{ .select, insn.condition().len > 0 and insn.kind == .plain },
        .{ .branch, insn.kind == .branch },
        .{ .vector, insn.isVector() },
        .{ .float, !insn.isVector() and insn.op[0] == 'f' and insn.kind == .plain },
        .{ .multiply, insn.cost.unit == .multiply },
    };
    for (kinds) |kind| {
        if (kind[1]) {
            counts.getPtr(kind[0]).* += share;
        }
    }
}

fn onStack(insn: Insn) bool {
    return if (insn.mem) |access| arm.isStackBase(access.base) else false;
}

/// Copies and what puts a constant or one value into a vector are not work on many items.
fn worksOnVectors(insn: Insn) bool {
    if (!insn.isVector() or insn.kind != .plain) return false;
    const idle = [_]S{ "mov", "movi", "dup", "fmov", "umov", "cnt", "addv", "uaddlv", "ins" };
    for (idle) |op| if (insn.is(op)) return false;
    return true;
}

fn isBitwise(insn: Insn) bool {
    const ops = [_]S{ "and", "orr", "eor", "bic", "orn", "mvn", "not", "bsl", "bit", "bif", "eor3", "bcax" };
    for (ops) |op| if (insn.is(op)) return true;
    return false;
}

const Finder = struct {
    a: Allocator,
    p: *const Program,
    function: Function,
    facts: *Facts,
    live: Live,
    checks: f32 = 0,
    lists: enums.EnumArray(Waste, ArrayList(u32)) = .initFill(.empty),

    fn add(finder: *Finder, waste: Waste, insn: u32) !void {
        const list = finder.lists.getPtr(waste);
        if (list.items.len > 0 and mem.findScalar(u32, list.items, insn) != null) return;
        try list.append(finder.a, insn);
    }

    fn run(finder: *Finder) !void {
        const shares = finder.facts.shares;
        var written: Regs = .empty;
        var stores = false;
        for (finder.inside()) |i| {
            const block = finder.function.blocks[i];
            for (finder.p.body(block)) |insn| {
                written.setUnion(insn.writes);
                if (insn.kind == .call or insn.kind == .call_register) stores = true;
                if (insn.kind == .store and !onStack(insn)) stores = true;
            }
        }
        for (shares.blocks, shares.share) |i, share| {
            // A way out is not part of a turn.
            if (share < 0.02) continue;
            const block = finder.function.blocks[i];
            try finder.check(block, share);
            try finder.deadIn(i);
            for (finder.p.body(block), block.first..) |insn, at| {
                try finder.visit(insn, @intCast(at), written, stores);
            }
        }
        for (enums.values(Waste)) |waste| {
            const list = finder.lists.get(waste).items;
            finder.facts.waste.set(waste, list);
            for (list) |i| finder.facts.wasted.getPtr(waste).* += shares.of(Program.blockOf(finder.function, i).?);
        }
    }

    fn inside(finder: Finder) []const u32 {
        const loop = finder.facts.loop orelse return finder.facts.shares.blocks;
        return finder.function.loops[loop].blocks;
    }

    /// The branch around a panic, and the comparison before it when nothing else needs that.
    fn check(finder: *Finder, block: flow.Block, share: f32) !void {
        const p = finder.p;
        const at = block.end - 1;
        const branch = p.insns[at];
        if (branch.kind != .branch) return;
        const bad = for (block.next) |to| {
            if (finder.function.blocks[to].dead_end) break to;
        } else return;
        finder.checks += share;
        const compare: ?u32 = if (at > block.first and branch.reads.isSet(arm.flags) and
            p.insns[at - 1].writes.isSet(arm.flags)) at - 1 else null;
        const waste = finder.kindOf(bad, branch, if (compare) |i| p.insns[i] else null);
        try finder.add(waste, at);
        const i = compare orelse return;
        // `adds` and `subs` also give the sum.
        const only = p.insns[i].writes.count() == 1;
        if (only and !finder.flagsReadAfter(block)) try finder.add(waste, i);
    }

    fn flagsReadAfter(finder: Finder, block: flow.Block) bool {
        for (block.next) |to| {
            for (finder.p.body(finder.function.blocks[to])) |insn| {
                if (insn.reads.isSet(arm.flags)) return true;
                if (insn.writes.isSet(arm.flags)) break;
            }
        }
        return false;
    }

    /// By the function that it calls where that has a name, else by what is compared.
    fn kindOf(finder: Finder, bad: u32, branch: Insn, compare: ?Insn) Waste {
        const block = finder.function.blocks[bad];
        for (finder.function.calls) |call| {
            if (call.at < block.first or call.at >= block.end or call.to != .function) continue;
            for (finder.p.functions[call.to.function].names) |symbol| {
                for ([_]S{ "bounds", "slice_", "index_fail" }) |word| {
                    if (mem.find(u8, symbol.name, word) != null) return .bounds_check;
                }
                if (mem.find(u8, symbol.name, "overflow") != null) return .overflow_check;
                if (mem.find(u8, symbol.name, "div") != null) return .other_check;
            }
        }
        const how = branch.condition();
        const before = compare orelse return .other_check;
        const adds = before.is("adds") or before.is("subs") or before.is("cmn");
        for ([_]S{ "vs", "vc" }) |one| if (mem.eql(u8, how, one)) return .overflow_check;
        for ([_]S{ "hs", "lo", "hi", "ls" }) |one| {
            if (mem.eql(u8, how, one)) {
                return if (adds and before.first() != null) .overflow_check else .bounds_check;
            }
        }
        return .other_check;
    }

    fn deadIn(finder: *Finder, index: u32) !void {
        const block = finder.function.blocks[index];
        var after = finder.live.out[index];
        var i = block.end;
        while (i > block.first) {
            i -= 1;
            const insn = finder.p.insns[i];
            const plain = insn.kind == .plain or insn.kind == .load and !insn.is("ldaxr") and !insn.is("ldxr");
            const read = after.intersectWith(insn.writes).count() > 0;
            if (plain and insn.writes.count() > 0 and !read and !insn.writes.isSet(arm.sp)) {
                try finder.add(.dead, i);
                // Without it, what it reads may be dead as well.
                continue;
            }
            Live.before(&after, insn, finder.p, finder.function);
        }
    }

    fn visit(finder: *Finder, insn: Insn, at: u32, written: Regs, stores: bool) !void {
        const in_loop = finder.facts.loop != null;
        if (onStack(insn)) {
            if (!in_loop and finder.savesForCaller(insn)) return;
            return finder.add(.stack, at);
        }
        if (insn.cost.unit == .divide and finder.facts.divides_by == null) {
            if (arm.register(insn.operand(2))) |reg| {
                if (flow.valueOf(finder.p, finder.function, at, reg)) |value| {
                    if (value == .number and value.number != 0) finder.facts.divides_by = value.number;
                }
            }
        }
        if (insn.is("cset")) return finder.condition(insn, at);
        if (!in_loop) return;
        if (insn.kind == .load) {
            const access = insn.mem orelse return finder.add(.same_load, at);
            const moves = written.isSet(access.base) or access.advance != 0 or
                (if (access.index) |reg| written.isSet(reg) else false);
            if (!moves and !stores) try finder.add(.same_load, at);
            return;
        }
        if (insn.kind != .plain) return;
        const copies = insn.is("mov") or insn.is("movz") or insn.is("movn");
        if ((copies and insn.constant != null or insn.is("movi") or insn.is("adrp") or insn.is("movk")) and
            finder.wholeConstant(at, insn)) return finder.add(.constant, at);
        if (copies and insn.reads.count() == 1 and insn.lane == 0) try finder.add(.move, at);
    }

    /// Not one that starts a value which then changes, as a counter's 0 before an inner loop does.
    fn wholeConstant(finder: Finder, at: u32, insn: Insn) bool {
        const reg = insn.first() orelse return false;
        const block = finder.function.blocks[Program.blockOf(finder.function, at).?];
        for (finder.p.insns[at + 1 .. block.end]) |later| {
            const again = later.writes.isSet(reg);
            if (later.reads.isSet(reg)) {
                if (!again or later.is("movk")) return true;
                return !later.reads.isSet(reg) or later.operand(0).len > 0 and later.kind == .plain and
                    arm.register(later.operand(1)) != reg;
            }
            if (again) return false;
        }
        return false;
    }

    /// `cset x9, lo` and later in the block `cmp x9, #0` or `cbnz x9`.
    fn condition(finder: *Finder, insn: Insn, at: u32) !void {
        const reg = insn.first() orelse return;
        const block = finder.function.blocks[Program.blockOf(finder.function, at).?];
        for (finder.p.insns[at + 1 .. block.end], at + 1..) |later, i| {
            if (later.reads.isSet(reg)) {
                const branches = later.is("cbz") or later.is("cbnz") or later.is("tbz") or later.is("tbnz");
                if (!branches and !(later.is("cmp") and later.constant == 0)) return;
                try finder.add(.condition, at);
                if (later.is("cmp")) try finder.add(.condition, @intCast(i));
                return;
            }
            if (later.writes.isSet(reg)) return;
        }
    }

    /// Of what a function saves at its start and restores at its end.
    fn savesForCaller(finder: Finder, insn: Insn) bool {
        _ = finder;
        var words = mem.tokenizeAny(u8, insn.args[0 .. mem.findScalar(u8, insn.args, '[') orelse 0], ", ");
        while (words.next()) |word| {
            const reg = arm.register(word) orelse return false;
            const saved = reg >= 19 and reg <= 30 or reg >= arm.first_vector + 8 and reg < arm.first_vector + 16;
            if (!saved) return false;
        }
        return true;
    }
};

/// A register at the end of a turn, as one at its start and a distance.
const Symbol = struct { from: Reg, off: i64 };
const symbol_count = 65;

const Access = struct { base: ?Symbol, index: ?Symbol, shift: u6, each: u8, store: bool, at: u32 };

fn streamsOf(a: Allocator, p: *const Program, function: Function, shares: cost.Shares) ![]const Stream {
    var regs: [symbol_count]?Symbol = undefined;
    for (&regs, 0..) |*reg, i| reg.* = .{ .from = @intCast(i), .off = 0 };
    var accesses: ArrayList(Access) = .empty;
    for (shares.path) |at| {
        const block = function.blocks[at];
        for (p.body(block), block.first..) |insn, i| {
            if (insn.mem) |access| if (!arm.isStackBase(access.base)) try accesses.append(a, .{
                .base = regs[access.base],
                .index = if (access.index) |reg| regs[reg] else .{ .from = arm.flags, .off = 0 },
                .shift = access.shift,
                .each = access.each,
                .store = insn.kind == .store,
                .at = @intCast(i),
            });
            advance(&regs, insn);
        }
    }
    var out: ArrayList(Stream) = .empty;
    for (accesses.items) |access| {
        const base = strideOf(regs, access.base orelse continue) orelse continue;
        const index = strideOf(regs, access.index orelse continue) orelse continue;
        const stride = @abs(base +% (index << access.shift));
        if (stride == 0 or stride > 1 << 16) continue;
        for (out.items) |*known| {
            if (known.stride != stride or known.stores != access.store) continue;
            known.each = @max(known.each, access.each);
            break;
        } else try out.append(a, .{
            .stride = @intCast(stride),
            .each = access.each,
            .stores = access.store,
            .at = access.at,
        });
    }
    mem.sort(Stream, out.items, {}, struct {
        // Of a loop that reads one thing and writes another, what it reads says how many items there are.
        fn before(_: void, x: Stream, y: Stream) bool {
            if (x.stores != y.stores) return y.stores;
            return x.stride > y.stride;
        }
    }.before);
    return out.items;
}

/// How far the register that the address starts from moves in one turn. Null when that is not the same each time.
fn strideOf(end: [symbol_count]?Symbol, at: Symbol) ?i64 {
    // The flags stand for no index at all.
    if (at.from == arm.flags) return 0;
    const last = end[at.from] orelse return null;
    return if (last.from == at.from) last.off else null;
}

fn advance(regs: *[symbol_count]?Symbol, insn: Insn) void {
    const moved = if (insn.mem) |access| access.advance else 0;
    const base: ?Symbol = if (insn.mem) |access| regs[access.base] else null;
    var result: ?Symbol = null;
    const from = arm.register(insn.operand(1));
    if (insn.kind == .plain and insn.lane == 0) {
        if (from) |reg| {
            if (regs[reg]) |symbol| {
                if (insn.is("mov")) result = symbol;
                const adds = insn.is("add") or insn.is("adds");
                const takes = insn.is("sub") or insn.is("subs");
                if ((adds or takes) and insn.constant != null and arm.register(insn.operand(2)) == null) {
                    const shifted = mem.find(u8, insn.args, "lsl #12") != null;
                    const amount = if (shifted) arm.number(insn.operand(2)).? << 12 else insn.constant.?;
                    result = .{ .from = symbol.from, .off = if (adds) symbol.off +% amount else symbol.off -% amount };
                }
            }
        }
    }
    var it = insn.writes.iterator(.{});
    while (it.next()) |reg| regs[reg] = null;
    if (result) |symbol| {
        if (insn.first()) |reg| {
            regs[reg] = symbol;
        }
    }
    if (moved != 0) regs[insn.mem.?.base] = if (base) |symbol|
        .{ .from = symbol.from, .off = symbol.off +% moved }
    else
        null;
    if (insn.kind == .call or insn.kind == .call_register) {
        for (0..19) |reg| regs[reg] = null;
    }
}

fn loopFacts(a: Allocator, text: S) !struct { Program, Facts } {
    const p = try flow.fromText(a, text);
    const facts = try factsOf(a, &p, 0, 0, null);
    return .{ p, facts };
}

fn expectWaste(p: Program, facts: Facts, waste: Waste, addrs: []const u64) !void {
    errdefer std.debug.print("{t}\n", .{waste});
    const found = facts.waste.get(waste);
    try testing.expectEqual(addrs.len, found.len);
    for (addrs) |addr| try testing.expect(mem.findScalar(u32, found, p.at(addr).?) != null);
}

test "a bounds check in a loop is found with its comparison, and the loop costs less without it" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const p, const facts = try loopFacts(a,
        \\0000000000001000 <f>:
        \\    1000:  cmp x9, x1
        \\    1004:  b.hs 0x1024 <f+0x24>
        \\    1008:  ldr w10, [x0, x9, lsl #2]
        \\    100c:  add x8, x8, x10
        \\    1010:  add x9, x9, #0x1
        \\    1014:  cmp x9, x2
        \\    1018:  b.ne 0x1000 <f>
        \\    101c:  mov x0, x8
        \\    1020:  ret
        \\    1024:  brk #0x1
    );
    try testing.expectEqual(4, facts.step().?.stride);
    try testing.expectEqual(1, facts.items(4));
    try testing.expectEqual(0, facts.width);
    try expectWaste(p, facts, .bounds_check, &.{ 0x1000, 0x1004 });
    try expectWaste(p, facts, .dead, &.{});
    const less = try facts.without(a, &p, facts.waste.get(.bounds_check));
    try testing.expectApproxEqAbs(facts.turn.instructions - 2, less.instructions, 0.01);
}

test "a vector loop says how many items it handles, however its pointers move" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    _, const facts = try loopFacts(arena.allocator(),
        \\    1000:  ldp q2, q3, [x9, #-0x20]
        \\    1004:  ldp q4, q5, [x9], #0x40
        \\    1008:  add.4s v0, v2, v0
        \\    100c:  add.4s v1, v3, v1
        \\    1010:  add.4s v6, v4, v6
        \\    1014:  add.4s v7, v5, v7
        \\    1018:  subs x10, x10, #0x10
        \\    101c:  b.ne 0x1000
        \\    1020:  ret
    );
    try testing.expectEqual(64, facts.step().?.stride);
    try testing.expectEqual(16, facts.items(4));
    try testing.expectEqual(4, facts.lane);
    try testing.expectEqual(16, facts.width);
}

test "waste of a register allocator and of a selector: spills, constants, 0 or 1, dead results" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const p, const facts = try loopFacts(arena.allocator(),
        \\    1000:  ldr x8, [sp, #0x18]
        \\    1004:  ldrb w9, [x0], #0x1
        \\    1008:  mov w10, #0x6666
        \\    100c:  mul w9, w9, w10
        \\    1010:  add x8, x8, x9
        \\    1014:  str x8, [sp, #0x18]
        \\    1018:  udiv x11, x8, x9
        \\    101c:  ldr x12, [x20]
        \\    1020:  cmp x9, x12
        \\    1024:  cset x13, lo
        \\    1028:  cbz x13, 0x1000
        \\    102c:  mov x11, #0x0
        \\    1030:  ret
    );
    try expectWaste(p, facts, .stack, &.{ 0x1000, 0x1014 });
    try expectWaste(p, facts, .constant, &.{0x1008});
    try expectWaste(p, facts, .same_load, &.{0x101c});
    try expectWaste(p, facts, .condition, &.{0x1024});
    try expectWaste(p, facts, .dead, &.{0x1018});
    try testing.expectEqual(1, facts.counts.get(.divide));
}
