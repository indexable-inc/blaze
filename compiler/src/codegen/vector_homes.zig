//! Vector values on the way to machine code. The scalar allocator gives out words, so every vector gets a
//! home of 16 bytes on the stack, and each operation on values becomes one on homes. `registers` then
//! puts the homes that only vector operations touch in vector registers, over the whole function.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const Bits = @import("../fast/bitset.zig").Bitset;
const loop_tree = @import("../ir/opt.zig").loop_tree;
const Function = ssa.Function;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const ArrayList = std.ArrayList;
const Random = std.Random;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const testing = std.testing;
const debug = std.debug;

const Builder = struct {
    a: Allocator,
    source: *const Function,
    out: Function,
    /// From the values of the source, and from those that `fresh` made, to the values of `out`.
    map: ArrayList(Id) = .empty,

    fn emit(b: *Builder, x: ssa.Inst) !void {
        try b.out.insts.append(b.a, x);
    }

    /// Emits a value of our own. Its name is one that operands may use before the final numbering.
    fn fresh(b: *Builder, x: ssa.Inst) !Id {
        try b.map.append(b.a, @intCast(b.out.insts.len));
        try b.emit(x);
        return @intCast(b.map.items.len - 1);
    }

    fn vector(b: *Builder, op: ssa.VectorOp, ty: ssa.IrType, args: []const Id) !void {
        return b.encoded(op.encode(), ty, args);
    }

    fn vectorWide(b: *Builder, op: ssa.VectorOp, ty: ssa.IrType, args: []const Id) !void {
        return b.encoded(op.encodeWide(), ty, args);
    }

    fn encoded(b: *Builder, aux: u32, ty: ssa.IrType, args: []const Id) !void {
        const start: u32 = @intCast(b.out.call_args.items.len);
        try b.out.call_args.appendSlice(b.a, args);
        try b.emit(.{ .op = .vector, .ty = ty, .lhs = start, .rhs = @intCast(args.len), .aux = aux });
    }

    fn home(b: *Builder, id: Id) !void {
        b.map.items[id] = @intCast(b.out.insts.len);
        try b.emit(slot);
    }

    fn address(b: *Builder, base: Id, offset: u32) !Id {
        if (offset == 0) return base;
        const by = try b.fresh(ssa.Inst.makeConst(.u64, offset));
        return b.fresh(.{ .op = .add, .ty = .ptr, .lhs = base, .rhs = by });
    }

    const slot: ssa.Inst = .{ .op = .stack_alloc, .ty = .ptr, .lhs = 16, .rhs = 16 };
    const slot32: ssa.Inst = .{ .op = .stack_alloc, .ty = .ptr, .lhs = 32, .rhs = 16 };
};

/// `no ^ (mask & (yes ^ no))`: the bits of `yes` where the mask has ones, of `no` where it has zeros.
pub const Pick = struct {
    mask: Id,
    yes: Id,
    no: Id,
    /// The two operations that nothing else reads. The last one becomes `vpick128`.
    inner: [2]Id,

    fn operands(f: *const Function, id: Id, op: ssa.VectorOp) ?[2]Id {
        const x = f.insts.get(id);
        return if (x.op == .v128 and x.aux == op.encode()) .{ x.lhs, x.rhs } else null;
    }

    pub fn of(f: *const Function, uses: []const u32, id: Id) ?Pick {
        const last = operands(f, id, .vxor128) orelse return null;
        for ([2][2]Id{ last, .{ last[1], last[0] } }) |outer| {
            const kept = operands(f, outer[1], .vand128) orelse continue;
            if (uses[outer[1]] != 1) continue;
            for ([2][2]Id{ kept, .{ kept[1], kept[0] } }) |both| {
                const apart = operands(f, both[1], .vxor128) orelse continue;
                if (uses[both[1]] != 1) continue;
                // The mask is taken before anything is written, so it may be one of the two.
                if (apart[0] == outer[0]) {
                    return .{ .mask = both[0], .yes = apart[1], .no = outer[0], .inner = .{ outer[1], both[1] } };
                }
                if (apart[1] == outer[0]) {
                    return .{ .mask = both[0], .yes = apart[0], .no = outer[0], .inner = .{ outer[1], both[1] } };
                }
            }
        }
        return null;
    }

    /// How often each vector is read.
    fn count(a: Allocator, f: *const Function) ![]u32 {
        const uses = try a.alloc(u32, f.insts.len);
        @memset(uses, 0);
        for (f.insts.items(.op), f.insts.items(.lhs), f.insts.items(.rhs), 0..) |op, l, r, i| switch (op) {
            .v128 => {
                uses[l] += 1;
                uses[r] += 1;
            },
            .vfma => {
                uses[l] += 1;
                uses[r] += 1;
                uses[f.insts.items(.aux)[i]] += 1;
            },
            .encoded => for (f.callArgsOf(@intCast(i))) |v| {
                uses[v] += 1;
            },
            .store128 => uses[r] += 1,
            .copy => uses[l] += 1,
            .phi => for (f.phiArgsOf(@intCast(i))) |inc| {
                uses[inc.value] += 1;
            },
            else => {},
        };
        return uses;
    }
};

/// The object of the frame that a peek reads from, and how many bytes from its start on the peek reads.
pub fn peeked(f: *const Function, i: usize) ?struct { object: Id, bytes: u32 } {
    var at = f.insts.items(.lhs)[i];
    var bytes: u64 = @as(u64, f.insts.items(.rhs)[i]) + 16;
    while (true) {
        const x = f.insts.get(at);
        const l, const r, const scale: u64 = switch (x.op) {
            .stack_alloc => return .{ .object = at, .bytes = math.cast(u32, bytes) orelse return null },
            .copy, .reinterpret => {
                at = x.lhs;
                continue;
            },
            .add => .{ x.lhs, x.rhs, 1 },
            .gep => .{ x.lhs, x.rhs, x.aux },
            else => return null,
        };
        const known = for ([2][2]Id{ .{ l, r }, .{ r, l } }) |way| {
            if (f.insts.items(.op)[way[1]] == .const_u64) break way;
            if (x.op == .gep) return null;
        } else return null;
        const more = math.mul(u64, f.constValueAt(known[1]), scale) catch return null;
        bytes = math.add(u64, bytes, more) catch return null;
        at = known[0];
    }
}

/// A home preserves all lanes across calls and freezes a load even if its source is overwritten.
pub fn lower(a: Allocator, source: *const Function) !?Function {
    const ops = source.insts.items(.op);
    const tys = source.insts.items(.ty);
    var count: usize = 0;
    for (tys, ops) |t, op| count += @intFromBool(t.isVector() or op == .store128 or op == .v128);
    if (count == 0) return null;
    if (source.insts.len + 12 * count >= NONE or source.call_args.items.len + 16 * count >= NONE) {
        return error.UnsupportedOp;
    }
    ssa.validateFunc(a, source, null) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => {
            // An optimizer pass broke the function. Without its name and the reason nobody could find which.
            if (!@import("builtin").is_test) std.log.err("the optimizer left {s} wrong: {t}", .{ source.name, err });
            return error.UnsupportedOp;
        },
    };
    var b: Builder = .{ .a = a, .source = source, .out = source.emptyBody() };
    errdefer b.out.deinit(a);
    defer b.map.deinit(a);
    const out = &b.out;
    try out.blocks.appendSlice(a, source.blocks.items);
    try out.block_preds.appendSlice(a, source.block_preds.items);
    try out.phi_incomings.appendSlice(a, source.phi_incomings.items);
    try b.map.resize(a, source.insts.len);
    try out.insts.ensureTotalCapacity(a, source.insts.len + 4 * count);

    // Every edge writes the phi's second home, and the block copies it when all its phis are there.
    // So a phi may read another phi of its block, and an edge needs no block of its own.
    // The exit and the next turn of a loop can share a write. Keep unrelated joins
    // independent so that one loop's register choices do not constrain another.
    const incoming = try a.alloc(Id, source.insts.len);
    defer a.free(incoming);
    var all_phis: ArrayList(Id) = .empty;
    defer all_phis.deinit(a);
    for (ops, tys, 0..) |op, t, p| if (op == .phi and t.isVector()) try all_phis.append(a, @intCast(p));
    const phis = all_phis.items.len != 0;

    const uses = try Pick.count(a, source);
    defer a.free(uses);
    // What a pick reads was made before the operations it replaces, so it is there where the last of them is.
    var gone = try Bits.init(a, source.insts.len);
    defer gone.deinit(a);
    var chosen = try Bits.init(a, source.insts.len);
    defer chosen.deinit(a);
    var back = if (@import("../ir/opt.zig").passes.runs(.picks)) source.insts.len else 0;
    while (back > 0) {
        back -= 1;
        if (gone.get(back)) continue;
        const pick = Pick.of(source, uses, @intCast(back)) orelse continue;
        // One pick may have ended in an operation of the other. Then the first of them stands.
        if (chosen.get(pick.inner[0]) or
            chosen.get(pick.inner[1]) or
            gone.get(pick.mask) or
            gone.get(pick.yes) or
            gone.get(pick.no))
        {
            continue;
        }
        chosen.set(back);
        for (pick.inner) |id| gone.set(id);
    }

    // A peek may read behind an object. In the frame that would be a place of somebody else, so the object gets the
    // room.
    var room: std.AutoHashMapUnmanaged(Id, u32) = .empty;
    defer room.deinit(a);
    for (ops, 0..) |op, k| {
        if (op == .peek128) {
            if (peeked(source, k)) |p| {
                const known = try room.getOrPutValue(a, p.object, source.insts.items(.lhs)[p.object]);
                known.value_ptr.* = @max(known.value_ptr.*, p.bytes);
            }
        }
    }

    for (source.blocks.items, out.blocks.items, 0..) |block, *to, n| {
        to.inst_start = @intCast(out.insts.len);
        var moves: u32 = block.inst_end - 1;
        const last = ops[moves];
        if (last == .unwind or
            (last == .branch and moves - 1 == source.insts.items(.lhs)[moves] and ops[moves - 1].isCompare()))
        {
            moves -= 1;
        }
        const body = for (block.inst_start + 1..block.inst_end) |k| {
            if (ops[k] != (if (n == 0) ssa.Op.param else ssa.Op.phi)) break k;
        } else unreachable; // A terminator is neither.
        for (block.inst_start..block.inst_end) |at| {
            const id: Id = @intCast(at);
            var x = source.insts.get(at);
            if (phis and at == body) {
                if (n == 0) {
                    for (all_phis.items, 0..) |p, k| {
                        try b.home(p);
                        // Each is compared with all before it, so a function with very many goes without.
                        const before = all_phis.items[0..if (k < 256) k else 0];
                        incoming[p] = for (before[before.len -| 16..]) |q| {
                            if (together(source, incoming, before, incoming[q], p)) break incoming[q];
                        } else try b.fresh(Builder.slot);
                    }
                }
                for (block.inst_start + 1..body) |p| {
                    if (ops[p] == .phi and tys[p].isVector()) {
                        try b.vector(.vload128, .void, &.{ incoming[p], @intCast(p) });
                    }
                }
                try readExit(&b, @intCast(n), incoming, uses);
            }
            if (phis and at == moves) {
                const targets: [2]u32 = switch (last) {
                    .jump, .unwind => .{ source.insts.items(.aux)[block.inst_end - 1], NONE },
                    .branch => .{
                        source.insts.items(.rhs)[block.inst_end - 1],
                        source.insts.items(.aux)[block.inst_end - 1],
                    },
                    else => .{ NONE, NONE },
                };
                const first = out.insts.len;
                for (targets, 0..) |target, k| {
                    if (target == NONE or (k == 1 and target == targets[0])) continue;
                    var p = source.blocks.items[target].inst_start + 1;
                    while (ops[p] == .phi) : (p += 1) {
                        if (!tys[p].isVector()) continue;
                        for (source.phiArgsOf(p)) |inc| {
                            if (inc.block == n) {
                                const there =
                                    for (out.insts.items(.op)[first..], out.insts.items(.lhs)[first..]) |op, l| {
                                        if (op == .vector and out.call_args.items[l + 1] == incoming[p]) break true;
                                    } else false;
                                if (!there) try b.vector(.vload128, .void, &.{ inc.value, incoming[p] });
                                break;
                            }
                        }
                    }
                }
            }
            if (x.op == .phi and x.ty.isVector()) continue;
            if (x.op == .store128) {
                try b.vector(.vstore128, .void, &.{ x.rhs, try b.address(x.lhs, x.aux) });
                continue;
            }
            if (x.op == .v128) {
                const op = ssa.VectorOp.decode(x.aux) orelse return error.UnsupportedOp;
                if (gone.get(id)) {
                    b.map.items[id] = @intCast(out.insts.len);
                    try b.emit(.{ .op = .nop, .ty = .void });
                    continue;
                }
                if (x.ty.isVector()) try b.home(id);
                if (chosen.get(id)) {
                    const pick = Pick.of(source, uses, id).?;
                    try b.vector(.vload128, .void, &.{ pick.mask, id });
                    try b.vector(.vpick128, .void, &.{ pick.yes, pick.no, id });
                    continue;
                }
                var args: [3]Id = .{ x.lhs, x.rhs, NONE };
                const inputs = op.arity() - @intFromBool(op.vectorResult());
                if (op.vectorResult()) args[inputs] = id else b.map.items[id] = @intCast(out.insts.len);
                try b.encoded(x.aux, op.resultType(), args[0..op.arity()]);
                continue;
            }
            if (x.op == .vfma) {
                const vop: ssa.VectorOp = if (x.ty == .f32x4) .vmla_f32x4 else .vmla_f64x2;
                try b.home(id);
                try b.vector(.vload128, .void, &.{ x.aux, id });
                try b.vector(vop, .void, &.{ x.lhs, x.rhs, id });
                continue;
            }
            if (x.op == .encoded and x.ty.isVector()) {
                const code: ssa.Encoded = @bitCast(x.aux);
                const args = source.callArgsOf(id);
                if (ssa.Encoded.X86.decode(code)) |x86| {
                    if (x86.isWide256()) {
                        const a32 = try b.fresh(Builder.slot32);
                        const b32 = try b.fresh(Builder.slot32);
                        const r32 = try b.fresh(Builder.slot32);
                        try b.vector(.vpair256, .void, &.{ args[0], args[1], a32 });
                        try b.vector(.vpair256, .void, &.{ args[2], args[3], b32 });
                        var lo_code = code;
                        lo_code.onto = false;
                        const word = try b.fresh(ssa.Inst.makeConst(.u64, lo_code.encode()));
                        try b.vectorWide(.vcode2, .void, &.{ a32, b32, word, r32 });
                        try b.home(id);
                        try b.vector(if (code.onto) .vhi128 else .vlo128, .void, &.{ r32, id });
                        continue;
                    }
                }
                const word = try b.fresh(ssa.Inst.makeConst(.u64, x.aux));
                try b.home(id);
                if (code.onto) try b.vector(.vload128, .void, &.{ args[0], id });
                var all: [ssa.Encoded.most + 2]Id = undefined;
                const sources = args[@intFromBool(code.onto)..];
                @memcpy(all[0..sources.len], sources);
                all[sources.len..][0..2].* = .{ word, id };
                try b.vector(.encoded(code.onto, args.len), .void, all[0 .. sources.len + 2]);
                continue;
            }
            if (x.ty.isVector()) {
                try b.home(id);
                // Right before the load, whose instruction then has the sum in it.
                const from = switch (x.op) {
                    .load128, .peek128 => try b.address(x.lhs, x.rhs),
                    .copy => x.lhs,
                    else => return error.UnsupportedOp,
                };
                try b.vector(.vload128, .void, &.{ from, id });
                continue;
            }
            if (x.op.operands() == .arguments or x.op.operands() == .indirect) {
                const start: u32 = @intCast(out.call_args.items.len);
                try out.call_args.appendSlice(a, source.callArgsOf(id));
                x.lhs = start;
            }
            if (x.op == .stack_alloc) x.lhs = room.get(id) orelse x.lhs;
            b.map.items[id] = @intCast(out.insts.len);
            try b.emit(x);
        }
        to.inst_end = @intCast(out.insts.len);
    }
    ssa.remap.values(out, b.map.items);
    return b.out;
}

/// The backedge already wrote the next values. An exit with just that
/// predecessor can read them too, ending the live ranges at the copies
/// instead of carrying both names for the same vector out of the loop.
fn readExit(b: *Builder, n: ssa.BlockId, incoming: []const Id, uses: []const u32) !void {
    const f = b.source;
    const preds = f.predsOf(n);
    if (preds.len != 1 or preds[0] == n) return;
    const pred = preds[0];
    const loop = f.blocks.items[pred];
    const end = f.insts.get(loop.inst_end - 1);
    if (end.op != .branch or (end.rhs != pred and end.aux != pred)) return;
    const ops = f.insts.items(.op);
    var p = loop.inst_start + 1;
    while (ops[p] == .phi) : (p += 1) {
        if (!f.insts.items(.ty)[p].isVector()) continue;
        for (f.phiArgsOf(p)) |inc| {
            if (inc.block != pred or uses[inc.value] < 2) continue;
            if (inc.value <= p or inc.value >= loop.inst_end or ops[inc.value] == .phi) continue;
            try b.vector(.vload128, .void, &.{ incoming[p], inc.value });
        }
    }
}

test "unrelated vector joins leave their registers independent" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var f: Function = .{ .name = "joins" };
    for (0..2) |i| try f.insts.append(a, .{ .op = .phi, .ty = .u64x2, .lhs = @intCast(i * 2), .rhs = 2 });
    for (0..4) |i| try f.phi_incomings.append(a, .{ .block = @intCast(i), .value = @intCast(i + 2) });
    const inc = &f.phi_incomings.items[2];
    const incoming = [_]Id{ 7, NONE };
    try testing.expect(!together(&f, &incoming, &.{0}, 7, 1));
    inc.block = 1;
    try testing.expect(!together(&f, &incoming, &.{0}, 7, 1));
    inc.value = 3;
    try testing.expect(together(&f, &incoming, &.{0}, 7, 1));
}

/// Whether `p` can get its values through `home`, as those of `before` do that have it.
fn together(f: *const Function, incoming: []const Id, before: []const Id, home: Id, p: Id) bool {
    var shared = false;
    for (before) |q| {
        if (incoming[q] != home) continue;
        for (f.phiArgsOf(q)) |x| {
            for (f.phiArgsOf(p)) |y| {
                if (x.block != y.block) continue;
                if (x.value != y.value) return false;
                shared = true;
            }
        }
    }
    return shared;
}

const arm = @import("aarch64/vector_registers.zig");
/// A line of `Given` for each register, with those that nobody gets.
const lines_of_all = 32;

/// Target vector register bank: allocation order, callee-saved predicate, and per-instruction clobber mask.
pub const Bank = struct {
    order: []const u5,
    saved: *const fn (u5) bool,
    taken: *const fn (ssa.Op, u32) u32,
};

/// How an instruction uses its operand `j`, where that is a vector in memory that may be a register too.
const Access = enum { none, read, write, update };

fn access(op: ssa.VectorOp, j: usize, count: usize) Access {
    if (op == .cas128) return .none;
    if (op.vectorResult() and j + 1 == count) return if (op.updates()) .update else .write;
    if (op == .vstore128 and j == 1) return .write;
    return if (op.scalarInput(j)) .none else .read;
}

/// Positions of a home that hold its value: an instruction reads at `2 * i` and writes at `2 * i + 1`.
const Span = struct { from: u32, to: u32, next: u32 };

const Home = struct {
    slot: Id,
    uses: u32 = 0,
    block: u32 = NONE,
    global: bool = false,
    written: bool = false,
    spans: u32 = NONE,
    length: u32 = 0,
    weight: u64 = 0,
    /// How often it is read and written.
    gain: u64 = 0,
    /// The home that a copy joined this one to, or itself.
    parent: u32,
    register: u5 = 0,
};

const Copy = struct { from: u32, to: u32, weight: u64 };

const State = struct {
    a: Allocator,
    f: *const Function,
    homes: ArrayList(Home) = .empty,
    spans: ArrayList(Span) = .empty,
    copies: ArrayList(Copy) = .empty,

    fn root(s: *State, k: u32) u32 {
        var at = k;
        while (s.homes.items[at].parent != at) {
            const up = s.homes.items[at].parent;
            s.homes.items[at].parent = s.homes.items[up].parent;
            at = up;
        }
        return at;
    }

    fn add(s: *State, k: u32, from: u32, to: u32) !void {
        const h = &s.homes.items[k];
        try s.spans.append(s.a, .{ .from = from, .to = to, .next = h.spans });
        h.spans = @intCast(s.spans.items.len - 1);
        h.length += to - from + 1;
    }
};

fn fill(line: []usize, from: u32, to: u32) void {
    var at = from;
    while (at <= to) {
        const end = @min(to, at | 63);
        line[at / 64] |= mask(at, end);
        at = end + 1;
    }
}

fn freeOn(line: []const usize, from: u32, to: u32) bool {
    var at = from;
    while (at <= to) {
        const end = @min(to, at | 63);
        if (line[at / 64] & mask(at, end) != 0) return false;
        at = end + 1;
    }
    return true;
}

fn mask(from: u32, to: u32) usize {
    return (~@as(usize, 0) >> @intCast(63 - (to - from))) << @intCast(from & 63);
}

/// What the vectors of a function have, and what they leave.
pub const Given = struct {
    /// The register of each home, or 0 where it stays in memory. By the number of its slot, or empty.
    registers: []const u5 = &.{},
    /// Where each register is taken: a home needs it, or an instruction does. `words` words of positions each.
    lines: []usize = &.{},
    words: usize = 0,

    fn line(g: *const Given, r: u5) []usize {
        return g.lines[r * g.words ..][0..g.words];
    }

    /// Whether nothing wants `r` from position `from` to `to`.
    pub fn free(g: *const Given, r: u5, from: u32, to: u32) bool {
        return g.lines.len == 0 or freeOn(g.line(r), from, to);
    }
};

/// A vector register for each home that can have one. A home qualifies when nothing but vector
/// operations uses its address. Two homes share a register when no instruction needs both, and a copy
/// between two such homes joins them, so a value that goes round a loop stays where it is.
/// `often` says how often each block runs.
pub fn registers(scratch: Allocator, f: *const Function, counts: []const u32, often: []const u32) !Given {
    return registersFor(arm.bank, scratch, f, counts, often);
}

pub const Occupied = struct {
    /// Exact half-instruction live spans (`2*i` read, `2*i+1` write) of scalar values occupying `reg`.
    spans: []const Live = &.{},
    /// Single-instruction indices whose `[2*i, 2*i+1]` moments occupy `reg` (e.g. phi edge copies).
    insts: []const Inst = &.{},

    pub const Live = struct { reg: u5, spans: []const @import("alive.zig").Span };
    pub const Inst = struct { reg: u5, inst: u32 };
};

pub fn registersFor(
    bank: Bank,
    scratch: Allocator,
    f: *const Function,
    counts: []const u32,
    often: []const u32,
) !Given {
    return registersForWithOccupied(bank, scratch, f, counts, often, .{});
}

pub fn registersForWithOccupied(
    bank: Bank,
    scratch: Allocator,
    f: *const Function,
    counts: []const u32,
    often: []const u32,
    occupied: Occupied,
) !Given {
    var v = try survey(scratch, f, counts) orelse return .{};
    return v.assign(bank, often, occupied);
}

/// The homes that may be registers, and where each is needed.
const Survey = struct {
    s: State,
    /// The home of a slot, NONE where it must stay in memory.
    index: []u32,
    /// The bit of a home that lives across blocks.
    bit: []u32,
    live_in: []Bits,
    live_out: []Bits,
    /// Whether there are any such bits.
    across: bool,

    fn assign(v: *Survey, bank: Bank, often: []const u32, occupied: Occupied) !Given {
        return give(bank, &v.s, v.index, v.bit, v.across, v.live_out, often, occupied);
    }
};

fn survey(scratch: Allocator, f: *const Function, counts: []const u32) !?Survey {
    const ops = f.insts.items(.op);
    const aux = f.insts.items(.aux);
    if (mem.findScalar(ssa.Op, ops, .vector) == null) return null;
    var s: State = .{ .a = scratch, .f = f };
    const index = try scratch.alloc(u32, ops.len);
    @memset(index, NONE);
    for (f.blocks.items, 0..) |block, n| {
        for (block.inst_start..block.inst_end) |i| {
            if (ops[i] == .syscall and ssa.VectorOp.decode(aux[i]) != null) return null;
            if (ops[i] != .vector) continue;
            const op = ssa.VectorOp.decode(aux[i]) orelse return null;
            const args = f.callArgsOf(@intCast(i));
            if (args.len != op.arity()) return null;
            for (args, 0..) |v, j| {
                const how = access(op, j, args.len);
                if (how == .none or ops[v] != .stack_alloc) continue;
                if (f.insts.items(.lhs)[v] != op.slotBytes(aux[i], j)) continue;
                if (index[v] == NONE) {
                    index[v] = @intCast(s.homes.items.len);
                    try s.homes.append(scratch, .{
                        .slot = v,
                        .parent = index[v],
                        .block = @intCast(n),
                        .global = how != .write,
                    });
                }
                const h = &s.homes.items[index[v]];
                h.global = h.global or h.block != n;
                h.written = h.written or how != .read;
                h.uses += 1;
            }
        }
    }
    const homes = s.homes.items;
    var globals: u32 = 0;
    // A home with another use is no candidate. The others that live across blocks get a bit each.
    const bit = try scratch.alloc(u32, homes.len);
    var candidates = false;
    for (homes, bit) |*h, *k| {
        k.* = NONE;
        if (counts[h.slot] != h.uses or !h.written) {
            index[h.slot] = NONE;
            continue;
        }
        candidates = true;
        if (!h.global) continue;
        k.* = globals;
        globals += 1;
    }
    if (!candidates) return null;
    const blocks = f.blocks.items;
    const live_in = try scratch.alloc(Bits, blocks.len);
    const live_out = try scratch.alloc(Bits, blocks.len);
    const bounded = @as(u64, globals) * blocks.len <= 1 << 24;
    if (!bounded) {
        for (homes, bit) |h, *k| {
            if (k.* != NONE) {
                index[h.slot] = NONE;
                k.* = NONE;
            }
        }
    }
    if (bounded and globals != 0) {
        try liveness(&s, index, bit, globals, live_in, live_out);
        // A path that reads it before any write finds what the frame held, not what a register did.
        for (homes, bit) |h, k| {
            if (k != NONE and live_in[0].get(k)) {
                index[h.slot] = NONE;
            }
        }
    }
    return .{
        .s = s,
        .index = index,
        .bit = bit,
        .live_in = live_in,
        .live_out = live_out,
        .across = bounded and globals != 0,
    };
}

fn give(
    bank: Bank,
    s: *State,
    index: []const u32,
    bit: []const u32,
    across: bool,
    live_out: []const Bits,
    often: []const u32,
    occupied: Occupied,
) !Given {
    const scratch = s.a;
    const f = s.f;
    const ops = f.insts.items(.op);
    const aux = f.insts.items(.aux);
    const homes = s.homes.items;
    const blocks = f.blocks.items;
    const depth = try scratch.alloc(u32, blocks.len);
    try ssa.loopDepths(scratch, f, try scratch.alloc(ssa.BlockId, blocks.len), depth);
    const words = 2 * ops.len / 64 + 1;
    const regs = try scratch.alloc(u5, ops.len);
    @memset(regs, 0);
    const given: Given = .{
        .registers = regs,
        .lines = try scratch.alloc(usize, lines_of_all * words),
        .words = words,
    };
    @memset(given.lines, 0);
    comptime debug.assert(@bitSizeOf(usize) == 64);
    for (occupied.spans) |item| {
        const line = given.line(item.reg);
        for (item.spans) |sp| {
            debug.assert(sp.chunk < words);
            line[sp.chunk] |= sp.bits;
        }
    }
    for (occupied.insts) |item| {
        debug.assert(item.inst < ops.len);
        fill(given.line(item.reg), 2 * item.inst, 2 * item.inst + 1);
    }
    // The position up to which a home is needed, while a block is read from its end.
    const until = try scratch.alloc(u32, homes.len);
    @memset(until, NONE);
    for (blocks, 0..) |block, n| {
        // `@min` with 12 has the type u4, too small for three times it.
        const weight = @as(u64, 1) << (@as(u6, 3) * @min(depth[n], 12));
        if (across) {
            for (homes, bit, until) |h, k, *u| {
                if (k != NONE and index[h.slot] != NONE and live_out[n].get(k)) u.* = 2 * block.inst_end - 1;
            }
        }
        var i = block.inst_end;
        while (i > block.inst_start) {
            i -= 1;
            var takes = bank.taken(ops[i], aux[i]);
            // What a call reads it has read before it takes the registers.
            while (takes != 0) : (takes &= takes - 1) {
                fill(given.line(@intCast(@ctz(takes))), 2 * i + @intFromBool(loses(ops[i])), 2 * i + 1);
            }
            switch (ops[i]) {
                .vector => {
                    const op = ssa.VectorOp.decode(aux[i]).?;
                    const args = f.callArgsOf(i);
                    for (args, 0..) |v, j| {
                        const k = index[v];
                        const how = access(op, j, args.len);
                        if (k == NONE or how == .none or how == .read) continue;
                        homes[k].weight += weight;
                        homes[k].gain += often[n];
                        try s.add(k, 2 * i + 1, if (until[k] == NONE) 2 * i + 1 else until[k]);
                        until[k] = NONE;
                    }
                    for (args, 0..) |v, j| {
                        const k = index[v];
                        const how = access(op, j, args.len);
                        if (k == NONE or how == .none or how == .write) continue;
                        homes[k].weight += weight;
                        homes[k].gain += often[n];
                        if (until[k] == NONE) until[k] = 2 * i;
                    }
                    if ((op == .vload128 or op == .vstore128) and index[args[0]] != NONE and index[args[1]] != NONE)
                        try s.copies.append(scratch, .{
                            .from = index[args[0]],
                            .to = index[args[1]],
                            .weight = weight,
                        });
                },
                else => {},
            }
        }
        // What is still needed came in with the block.
        if (across) {
            for (bit, until, 0..) |k, *u, h| {
                if (k == NONE or u.* == NONE) continue;
                try s.add(@intCast(h), 2 * block.inst_start, u.*);
                u.* = NONE;
            }
        }
    }
    try join(s, words);
    // Two moves for each register that has to be saved, however often this function runs.
    colour(bank, s, &given, index, 2 * @as(u64, often[0]));
    for (homes) |h| {
        if (index[h.slot] != NONE) {
            regs[h.slot] = homes[s.root(index[h.slot])].register;
        }
    }
    return given;
}

/// A vector of one constant byte takes an instruction to make, no more than to load it. So it is made where it is
/// read, and not where it came first: behind each call that lies between, and never on a way that does not read it. A
/// loop without a call gets it in front, if its turns read it at least as often as control comes to the loop. Null if
/// there is none.
pub fn constants(a: Allocator, scratch: Allocator, f: *const Function, masks: []const u32) !?Function {
    const ops = f.insts.items(.op);
    if (mem.findScalar(ssa.Op, ops, .vector) == null) return null;
    var v = try survey(scratch, f, try useCounts(scratch, f)) orelse return null;
    var l = try Late.init(scratch, f, &v, masks) orelse return null;
    for (l.fills) |*fill_| if (fill_.at != NONE) try l.place(fill_.*);
    return try l.apply(a);
}

/// Where each constant is made. A constant is lost at a call. What control does to the others is as in `split`.
const Late = struct {
    f: *const Function,
    v: *Survey,
    a: Allocator,
    often: []const u32,
    tree: ssa.DomInfo,
    nodes: []const loop_tree.Node,
    /// By home.
    fills: []Fill,
    /// By block, for a head: whether some turn may lose a register, and how often blocks run that do.
    calls: []bool,
    lost: []u64,
    owner: []u32,
    makes: ArrayList(Make) = .empty,

    /// The operation that writes a home, NONE if there are more or if it is another one.
    const Fill = struct { at: Id = NONE, writes: u32 = 0 };
    /// In front of `at`, what `fill` does.
    const Make = struct {
        at: u32,
        fill: Id,

        fn before(_: void, x: Make, y: Make) bool {
            return if (x.at != y.at) x.at < y.at else x.fill < y.fill;
        }
    };

    fn init(a: Allocator, f: *const Function, v: *Survey, masks: []const u32) !?Late {
        const ops = f.insts.items(.op);
        const blocks = f.blocks.items;
        const fills = try a.alloc(Fill, v.s.homes.items.len);
        @memset(fills, .{});
        for (ops, 0..) |op, i| {
            if (op == .vector) {
                const vector = ssa.VectorOp.decode(f.insts.items(.aux)[i]).?;
                const args = f.callArgsOf(@intCast(i));
                for (args, 0..) |id, j| {
                    const how = access(vector, j, args.len);
                    if (v.index[id] == NONE or how == .none or how == .read) continue;
                    const fill_ = &fills[v.index[id]];
                    fill_.writes += 1;
                    const constant = args.len == 2 and
                        vector.scalarInput(0) and
                        ops[args[0]] == .const_u64 and
                        vector.repeated(f.constValueAt(args[0])) != null;
                    fill_.at = if (constant and fill_.writes == 1) @intCast(i) else NONE;
                }
            }
        }
        var count: u64 = 0;
        for (fills) |x| count += @intFromBool(x.at != NONE);
        if (count == 0 or count * blocks.len > 1 << 22) return null;
        const tree = try ssa.computeDominators(a, f);
        const nodes = try loop_tree.build(a, f, &tree);
        const often = try ssa.frequency.runWithHeat(
            a,
            f,
            u32,
            masks,
            ssa.frequency.marked,
            ssa.frequency.maskHeat,
        );
        const calls = try a.alloc(bool, blocks.len);
        @memset(calls, false);
        const lost = try a.alloc(u64, blocks.len);
        @memset(lost, 0);
        const owner = try a.alloc(u32, ops.len);
        for (blocks, 0..) |block, b| {
            @memset(owner[block.inst_start..block.inst_end], @intCast(b));
            for (ops[block.inst_start..block.inst_end]) |op| {
                if (!loses(op)) continue;
                var head: u32 = if (nodes[b].header) @intCast(b) else nodes[b].parent;
                while (head != NONE) : (head = nodes[head].parent) {
                    calls[head] = true;
                    lost[head] += often[b];
                }
                break;
            }
        }
        return .{
            .f = f,
            .v = v,
            .a = a,
            .often = often,
            .tree = tree,
            .nodes = nodes,
            .fills = fills,
            .calls = calls,
            .lost = lost,
            .owner = owner,
        };
    }

    fn reads(l: *const Late, home: u32, i: usize) bool {
        if (l.f.insts.items(.op)[i] != .vector) return false;
        const op = ssa.VectorOp.decode(l.f.insts.items(.aux)[i]).?;
        const args = l.f.callArgsOf(@intCast(i));
        return for (args, 0..) |id, j| {
            if (l.v.index[id] == home and access(op, j, args.len) == .read) break true;
        } else false;
    }

    /// Whether each way back to the head comes from a block that can make it again at its end.
    fn returns(l: *const Late, head: u32) bool {
        const ops = l.f.insts.items(.op);
        for (l.f.predsOf(head)) |p| {
            if (l.tree.rpo_num[p] == NONE or l.tree.rpo_num[p] < l.tree.rpo_num[head]) continue;
            if (!l.tree.dominates(head, p) or ops[l.f.blocks.items[p].inst_end - 1] == .unwind) return false;
        }
        return true;
    }

    /// Makes the constant where it is read and not there. A loop that reads it more often than control comes to it and
    /// loses registers in it has it in all its blocks: from in front of it, and again behind what loses it.
    fn place(l: *Late, fill_: Fill) !void {
        const f = l.f;
        const ops = f.insts.items(.op);
        const blocks = f.blocks.items;
        const args = f.callArgsOf(fill_.at);
        const home = l.v.index[args[1]];
        // The turns of each loop that read it.
        const wanted = try l.a.alloc(u64, blocks.len);
        defer l.a.free(wanted);
        @memset(wanted, 0);
        const read = try l.a.alloc(bool, blocks.len);
        defer l.a.free(read);
        for (blocks, read, 0..) |block, *r, b| {
            r.* = for (block.inst_start..block.inst_end) |i| {
                if (l.reads(home, i)) break true;
            } else false;
            if (!r.*) continue;
            var head: u32 = if (l.nodes[b].header) @intCast(b) else l.nodes[b].parent;
            while (head != NONE) : (head = l.nodes[head].parent) wanted[head] += l.often[b];
        }
        // Whether the register has it at the end of a block.
        const has = try l.a.alloc(bool, blocks.len);
        defer l.a.free(has);
        @memset(has, false);
        // The heads of loops that keep it.
        const keeps = try l.a.alloc(bool, blocks.len);
        defer l.a.free(keeps);
        @memset(keeps, false);
        for (l.tree.rpo_order) |b| {
            var around: u32 = if (l.nodes[b].header) @intCast(b) else l.nodes[b].parent;
            while (around != NONE and !keeps[around]) around = l.nodes[around].parent;
            var kept = around != NONE;
            var here = b != 0;
            var into: u64 = 0;
            var ends = true;
            for (f.predsOf(b)) |p| {
                if (l.tree.rpo_num[p] == NONE) continue;
                if (l.tree.rpo_num[p] >= l.tree.rpo_num[b]) {
                    // Around a loop without a call it stays. Any other way back is not known yet.
                    here = here and l.nodes[b].header and l.tree.dominates(b, p) and (!l.calls[b] or l.returns(b));
                    continue;
                }
                if (has[p]) continue;
                into += l.often[p];
                // The constant and the home have to be there.
                ends = ends and ops[blocks[p].inst_end - 1] != .unwind and
                    l.tree.dominates(l.owner[args[0]], p) and l.tree.dominates(l.owner[args[1]], p);
            }
            if (here and !kept and l.nodes[b].header and l.calls[b]) {
                here = ends and wanted[b] > into + l.lost[b];
                kept = here;
                keeps[b] = here;
            }
            if (here and into != 0) {
                here = l.nodes[b].header and ends and (kept or wanted[b] >= into);
                if (here) {
                    for (f.predsOf(b)) |p| {
                        if (l.tree.rpo_num[p] == NONE or l.tree.rpo_num[p] >= l.tree.rpo_num[b] or has[p]) continue;
                        has[p] = true;
                        try l.makes.append(l.a, .{ .at = last(f, blocks[p]), .fill = fill_.at });
                    }
                }
            }
            if (kept) {
                if (!here) {
                    var start = blocks[b].inst_start + 1;
                    while (ops[start] == .phi or ops[start] == .caught) start += 1;
                    try l.makes.append(l.a, .{ .at = start, .fill = fill_.at });
                    here = true;
                }
                // Nothing goes between a call and the end of the block that it decides about.
                const end = if (ops[blocks[b].inst_end - 1] == .unwind) NONE else last(f, blocks[b]);
                for (blocks[b].inst_start..blocks[b].inst_end) |i| {
                    if (!here and (i == end or l.reads(home, i))) {
                        try l.makes.append(l.a, .{ .at = @intCast(i), .fill = fill_.at });
                        here = true;
                    }
                    if (loses(ops[i])) here = false;
                }
            } else if (read[b]) {
                for (blocks[b].inst_start..blocks[b].inst_end) |i| {
                    if (!here and l.reads(home, i)) {
                        try l.makes.append(l.a, .{ .at = @intCast(i), .fill = fill_.at });
                        here = true;
                    }
                    if (loses(ops[i])) here = false;
                }
            } else here = here and for (ops[blocks[b].inst_start..blocks[b].inst_end]) |op| {
                if (loses(op)) break false;
            } else true;
            has[b] = here;
        }
    }

    /// What ends a block, with the comparison that its branch may take in.
    fn last(f: *const Function, block: @TypeOf(f.blocks.items[0])) u32 {
        const end = block.inst_end - 1;
        const x = f.insts.get(end);
        const joined = x.op == .branch and end - 1 == x.lhs and f.insts.items(.op)[x.lhs].isCompare();
        return end - @intFromBool(joined);
    }

    fn apply(l: *Late, a: Allocator) !Function {
        const f = l.f;
        mem.sortUnstable(Make, l.makes.items, {}, Make.before);
        var out = f.emptyBody();
        errdefer out.deinit(a);
        try out.blocks.appendSlice(a, f.blocks.items);
        try out.block_preds.appendSlice(a, f.block_preds.items);
        try out.phi_incomings.appendSlice(a, f.phi_incomings.items);
        try out.call_args.appendSlice(a, f.call_args.items);
        try out.insts.ensureTotalCapacity(a, f.insts.len + l.makes.items.len);
        const map = try l.a.alloc(Id, f.insts.len);
        for (l.fills) |x| {
            if (x.at != NONE) {
                l.owner[x.at] = NONE;
            }
        }
        var next: usize = 0;
        for (f.blocks.items, out.blocks.items) |block, *to| {
            to.inst_start = @intCast(out.insts.len);
            for (block.inst_start..block.inst_end) |i| {
                while (next < l.makes.items.len and l.makes.items[next].at == i) : (next += 1) {
                    var x = f.insts.get(l.makes.items[next].fill);
                    const start: u32 = @intCast(out.call_args.items.len);
                    try out.call_args.appendSlice(a, f.callArgsOf(l.makes.items[next].fill));
                    x.lhs = start;
                    try out.insts.append(a, x);
                }
                map[i] = @intCast(out.insts.len);
                try out.insts.append(a, if (l.owner[i] == NONE) .{ .op = .nop, .ty = .void } else f.insts.get(i));
            }
            to.inst_end = @intCast(out.insts.len);
        }
        debug.assert(next == l.makes.items.len);
        ssa.remap.values(&out, map);
        return out;
    }
};

/// A vector that lives across a call has no register of its own, for no call keeps all of one. Here it gets one for the
/// ways without a call, and a second home in memory for the others: it goes there when it is written or before the
/// call, whichever runs less often, and comes back behind the call. Null where that saves nothing.
pub fn split(a: Allocator, scratch: Allocator, f: *const Function, masks: []const u32) !?Function {
    return splitFor(arm.bank, a, scratch, f, masks);
}

pub fn splitFor(bank: Bank, a: Allocator, scratch: Allocator, f: *const Function, masks: []const u32) !?Function {
    if (mem.findScalar(ssa.Op, f.insts.items(.op), .vector) == null) return null;
    for (f.insts.items(.op)) |op| {
        if (loses(op)) break;
    } else return null;
    const counts = try useCounts(scratch, f);
    var v = try survey(scratch, f, counts) orelse return null;
    const often = try ssa.frequency.runWithHeat(
        scratch,
        f,
        u32,
        masks,
        ssa.frequency.marked,
        ssa.frequency.maskHeat,
    );
    const given = (try v.assign(bank, often, .{})).registers;
    const splits = try Splits.look(scratch, &v, given, often) orelse return null;
    // One that finds no free register would only add moves. Without it others may find one.
    for (0..4) |_| {
        var out = try splits.apply(a);
        errdefer out.deinit(a);
        const now = (try registersFor(bank, scratch, &out, try useCounts(scratch, &out), often)).registers;
        var all = true;
        for (splits.each, 0..) |*x, k| {
            if (x.how != .stays) {
                const slot = splits.map[v.s.homes.items[k].slot];
                if (slot < now.len and now[slot] != 0) continue;
                x.how = .stays;
                all = false;
            }
        }
        if (all) {
            if (inMemory(&out, now, often) < inMemory(f, given, often)) return out;
            out.deinit(a);
            return null;
        }
        out.deinit(a);
    }
    return null;
}

pub fn useCounts(scratch: Allocator, f: *const Function) ![]u32 {
    const counts = try scratch.alloc(u32, f.insts.len);
    @memset(counts, 0);
    for (0..f.insts.len) |i| {
        var uses = f.operands(i);
        while (uses.next()) |use| {
            if (use.value < counts.len) {
                counts[use.value] += 1;
            }
        }
    }
    return counts;
}

/// How often homes of vectors are read and written in memory.
fn inMemory(f: *const Function, given: []const u5, often: []const u32) u64 {
    var sum: u64 = 0;
    for (f.blocks.items, often) |block, here| {
        for (block.inst_start..block.inst_end) |i| {
            if (f.insts.items(.op)[i] != .vector) continue;
            for (f.callArgsOf(@intCast(i))) |id| {
                if (f.insts.items(.op)[id] == .stack_alloc and (id >= given.len or given[id] == 0)) sum += here;
            }
        }
    }
    return sum;
}

const Splits = struct {
    v: *Survey,
    each: []Each,
    /// Calls that a home lives across, from the last instruction to the first.
    calls: []const Crossing,
    /// From the values of the function to those of the last copy that was made.
    map: []Id,

    const Each = struct {
        how: enum { stays, when_written, before_calls } = .stays,
        gain: u64 = 0,
        writes: u64 = 0,
        saves: u64 = 0,
        loads: u64 = 0,
        /// Some way behind a call is reached from elsewhere too, where the place in memory may be old.
        shared: bool = false,
        // While a block is read from its end.
        live: bool = false,
        next: enum { use, call } = .use,
    };
    const Crossing = struct {
        home: u32,
        call: u32,
        /// The register has the value before the call, so it may have to be saved.
        held: bool,
        /// Somebody wants it before the next call.
        wanted: bool,
        /// The call ends its block: the value comes back in the blocks behind it.
        last: bool,
    };

    fn look(scratch: Allocator, v: *Survey, given: []const u5, often: []const u32) !?Splits {
        const f = v.s.f;
        const homes = v.s.homes.items;
        const ops = f.insts.items(.op);
        const each = try scratch.alloc(Each, homes.len);
        @memset(each, .{});
        var calls: ArrayList(Crossing) = .empty;
        for (f.blocks.items, often, 0..) |block, here, n| {
            for (homes, v.bit, each) |h, bit, *x| {
                x.live = v.across and bit != NONE and v.index[h.slot] != NONE and v.live_out[n].get(bit);
                x.next = .use;
            }
            const first = calls.items.len;
            var i = block.inst_end;
            while (i > block.inst_start) {
                i -= 1;
                if (loses(ops[i])) {
                    for (homes, each, 0..) |h, *x, k| {
                        if (!x.live or h.slot < given.len and given[h.slot] != 0) continue;
                        try calls.append(scratch, .{
                            .home = @intCast(k),
                            .call = i,
                            .held = true,
                            .wanted = x.next == .use,
                            .last = i + 2 == block.inst_end and ops[i + 1] == .unwind,
                        });
                        x.next = .call;
                    }
                    continue;
                }
                if (ops[i] != .vector) continue;
                const op = ssa.VectorOp.decode(f.insts.items(.aux)[i]).?;
                const args = f.callArgsOf(i);
                for ([_]bool{ true, false }) |writes| {
                    for (args, 0..) |id, j| {
                        const k = v.index[id];
                        if (k == NONE) continue;
                        const how = access(op, j, args.len);
                        if (how == .none or writes and how == .read or !writes and how == .write) continue;
                        each[k].gain += here;
                        if (writes) each[k].writes += here;
                        each[k].live = !writes;
                        each[k].next = .use;
                    }
                }
            }
            // Behind a call that nobody wanted it from, the register has nothing.
            const here_calls = calls.items[first..];
            for (here_calls, 0..) |*c, at| {
                for (here_calls[at + 1 ..]) |before| {
                    if (before.home == c.home) {
                        c.held = before.wanted;
                        break;
                    }
                }
                const x = &each[c.home];
                if (c.held) x.saves += here;
                if (!c.wanted) continue;
                if (!c.last) {
                    x.loads += here;
                    continue;
                }
                for (f.terminator(@intCast(n)).edges()) |t| {
                    if (t == NONE or !v.live_in[t].get(v.bit[c.home])) continue;
                    // Each way into it counts it, which is the dearer guess.
                    x.loads += often[t];
                    for (f.predsOf(t)) |p| {
                        const end = f.blocks.items[p];
                        if (ops[end.inst_end - 1] != .unwind or
                            end.inst_end - end.inst_start < 2 or
                            !loses(ops[end.inst_end - 2]))
                        {
                            x.shared = true;
                        }
                    }
                }
            }
        }
        var any = false;
        for (each) |*x| {
            if (x.loads == 0 and x.saves == 0) continue;
            const early = x.writes;
            const late = if (x.shared) math.maxInt(u64) else x.saves;
            if (x.gain <= @min(early, late) +| x.loads) continue;
            x.how = if (late < early) .before_calls else .when_written;
            any = true;
        }
        if (!any) return null;
        return .{ .v = v, .each = each, .calls = calls.items, .map = try scratch.alloc(Id, ops.len) };
    }

    /// Moves between a register and its place in memory: in front of `at`.
    const Move = struct {
        at: u32,
        home: u32,
        out: bool,

        fn before(_: void, x: Move, y: Move) bool {
            if (x.at != y.at) return x.at < y.at;
            // What comes back from memory does so before it can go there again.
            if (x.out != y.out) return y.out;
            return x.home < y.home;
        }
    };

    fn apply(x: Splits, a: Allocator) !Function {
        const v = x.v;
        const f = v.s.f;
        const scratch = v.s.a;
        const homes = v.s.homes.items;
        const ops = f.insts.items(.op);
        var moves: ArrayList(Move) = .empty;
        for (f.insts.items(.aux), 0..) |aux, i| {
            if (ops[i] == .vector) {
                const op = ssa.VectorOp.decode(aux).?;
                const args = f.callArgsOf(@intCast(i));
                for (args, 0..) |id, j| {
                    const k = v.index[id];
                    if (k == NONE or x.each[k].how != .when_written) continue;
                    const how = access(op, j, args.len);
                    if (how == .write or how == .update) {
                        try moves.append(scratch, .{ .at = @intCast(i + 1), .home = k, .out = true });
                    }
                }
            }
        }
        var back = try Bits.init(scratch, homes.len * f.blocks.items.len);
        for (x.calls) |c| {
            const how = x.each[c.home].how;
            if (how == .stays) continue;
            if (how == .before_calls and c.held) {
                try moves.append(scratch, .{ .at = c.call, .home = c.home, .out = true });
            }
            if (!c.wanted) continue;
            if (!c.last) {
                try moves.append(scratch, .{ .at = c.call + 1, .home = c.home, .out = false });
                continue;
            }
            const end = f.insts.get(c.call + 1);
            for (end.edges()) |t| {
                if (t == NONE or !v.live_in[t].get(v.bit[c.home])) continue;
                const place = t * homes.len + c.home;
                if (back.get(place)) continue;
                back.set(place);
                const block = f.blocks.items[t];
                const at = for (block.inst_start + 1..block.inst_end) |i| {
                    if (ops[i] != .phi and ops[i] != .caught) break i;
                } else unreachable;
                try moves.append(scratch, .{ .at = @intCast(at), .home = c.home, .out = false });
            }
        }
        mem.sort(Move, moves.items, {}, Move.before);

        var out = f.emptyBody();
        errdefer out.deinit(a);
        try out.blocks.appendSlice(a, f.blocks.items);
        try out.block_preds.appendSlice(a, f.block_preds.items);
        try out.phi_incomings.appendSlice(a, f.phi_incomings.items);
        try out.call_args.appendSlice(a, f.call_args.items);
        try out.insts.ensureTotalCapacity(a, ops.len + moves.items.len + homes.len);
        const entry = f.blocks.items[0];
        const body = for (entry.inst_start + 1..entry.inst_end) |i| {
            if (ops[i] != .param) break i;
        } else unreachable;
        const second = try scratch.alloc(Id, homes.len);
        var next: usize = 0;
        for (f.blocks.items, out.blocks.items) |block, *to| {
            to.inst_start = @intCast(out.insts.len);
            for (block.inst_start..block.inst_end) |i| {
                if (i == body) {
                    for (x.each, second, 0..) |e, *id, k| {
                        if (e.how == .stays) continue;
                        id.* = @intCast(out.insts.len);
                        const slot_size = f.insts.items(.lhs)[homes[k].slot];
                        try out.insts.append(a, .{ .op = .stack_alloc, .ty = .ptr, .lhs = slot_size, .rhs = 16 });
                    }
                }
                // The operands are names of values here. The ones of the moves come when all are known.
                while (next < moves.items.len and moves.items[next].at == i) : (next += 1) {
                    const slot_bytes = f.insts.items(.lhs)[homes[moves.items[next].home].slot];
                    const move_aux = switch (slot_bytes) {
                        64 => ssa.VectorOp.vload128.encodeWide512(),
                        32 => ssa.VectorOp.vload128.encodeWide(),
                        else => ssa.VectorOp.vload128.encode(),
                    };
                    try out.insts.append(a, .{
                        .op = .vector,
                        .ty = .void,
                        .lhs = @intCast(f.call_args.items.len + 2 * next),
                        .rhs = 2,
                        .aux = move_aux,
                    });
                }
                x.map[i] = @intCast(out.insts.len);
                try out.insts.append(a, f.insts.get(i));
            }
            to.inst_end = @intCast(out.insts.len);
        }
        debug.assert(next == moves.items.len);
        ssa.remap.values(&out, x.map);
        for (moves.items) |m| {
            const register = x.map[homes[m.home].slot];
            try out.call_args.appendSlice(
                a,
                &(if (m.out) [2]Id{ register, second[m.home] } else [2]Id{ second[m.home], register }),
            );
        }
        return out;
    }
};

fn liveness(s: *State, index: []const u32, bit: []const u32, count: u32, live_in: []Bits, live_out: []Bits) !void {
    const f = s.f;
    const blocks = f.blocks.items;
    const defined = try s.a.alloc(Bits, blocks.len);
    for (live_in, live_out, defined) |*in, *out, *def| {
        in.* = try Bits.init(s.a, count);
        out.* = try Bits.init(s.a, count);
        def.* = try Bits.init(s.a, count);
    }
    for (blocks, 0..) |block, n| {
        for (block.inst_start..block.inst_end) |i| {
            if (f.insts.items(.op)[i] != .vector) continue;
            const op = ssa.VectorOp.decode(f.insts.items(.aux)[i]).?;
            const args = f.callArgsOf(@intCast(i));
            for ([_]bool{ false, true }) |writes| {
                for (args, 0..) |v, j| {
                    if (index[v] == NONE or bit[index[v]] == NONE) continue;
                    const k = bit[index[v]];
                    switch (access(op, j, args.len)) {
                        .none => {},
                        .read, .update => if (!writes and !defined[n].get(k)) live_in[n].set(k),
                        .write => if (writes and !live_in[n].get(k)) defined[n].set(k),
                    }
                }
            }
        }
    }
    // Each home's reads walk back to its writes, so a block is entered at most once for a home.
    var work: ArrayList(u32) = .empty;
    for (0..count) |k| {
        for (blocks, 0..) |_, n| if (live_in[n].get(k)) try work.append(s.a, @intCast(n));
        while (work.pop()) |n| {
            for (f.predsOf(n)) |p| {
                live_out[p].set(k);
                if (live_in[p].get(k) or defined[p].get(k)) continue;
                live_in[p].set(k);
                try work.append(s.a, p);
            }
        }
    }
}

/// Joins the two homes of a copy, the most frequent copy first, where the joined home never holds two values.
fn join(s: *State, words: usize) !void {
    if (s.copies.items.len == 0) return;
    mem.sortUnstable(Copy, s.copies.items, {}, struct {
        fn before(_: void, x: Copy, y: Copy) bool {
            return if (x.weight != y.weight)
                x.weight > y.weight
            else if (x.to != y.to)
                x.to < y.to
            else
                x.from < y.from;
        }
    }.before);
    const line = try s.a.alloc(usize, words);
    @memset(line, 0);
    // Bounds the work for a function with very long joined homes.
    var fuel: u64 = 1 << 24;
    for (s.copies.items) |copy| {
        const x = s.root(copy.from);
        const y = s.root(copy.to);
        if (x == y) continue;
        const cost = (s.homes.items[x].length + s.homes.items[y].length) / 32 + 8;
        if (cost > fuel) return;
        fuel -= cost;
        var last: u32 = NONE;
        var at = s.homes.items[x].spans;
        while (at != NONE) : (at = s.spans.items[at].next) {
            fill(line, s.spans.items[at].from, s.spans.items[at].to);
            last = at;
        }
        at = s.homes.items[y].spans;
        const apart = while (at != NONE) : (at = s.spans.items[at].next) {
            if (!freeOn(line, s.spans.items[at].from, s.spans.items[at].to)) break false;
        } else true;
        at = s.homes.items[x].spans;
        while (at != NONE) : (at = s.spans.items[at].next) {
            const span = s.spans.items[at];
            @memset(line[span.from / 64 .. span.to / 64 + 1], 0);
        }
        if (!apart or last == NONE) continue;
        s.spans.items[last].next = s.homes.items[y].spans;
        s.homes.items[x].length += s.homes.items[y].length;
        s.homes.items[x].weight += s.homes.items[y].weight;
        s.homes.items[x].gain += s.homes.items[y].gain;
        s.homes.items[y].parent = x;
    }
}

/// What a call takes from every register that `registers` gives out.
fn loses(op: ssa.Op) bool {
    return switch (op) {
        .call, .call_indirect, .syscall, .thread_addr => true,
        else => false,
    };
}

/// Homes with the most uses for the room they take choose first. A register keeps one line of positions. One
/// that the caller wants back costs `price`, and that is paid once for all homes in it.
fn colour(bank: Bank, s: *State, given: *const Given, index: []const u32, price: u64) void {
    const homes = s.homes.items;
    var count: usize = 0;
    // `block` is no longer needed: it keeps the order.
    for (homes, 0..) |h, k| {
        if (index[h.slot] == NONE or h.parent != k) continue;
        homes[count].block = @intCast(k);
        count += 1;
    }
    const Order = struct {
        homes: []const Home,
        order: []Home,

        pub fn lessThan(o: @This(), x: usize, y: usize) bool {
            const p = o.order[x].block;
            const q = o.order[y].block;
            const left = @as(u128, o.homes[p].weight) * o.homes[q].length;
            const right = @as(u128, o.homes[q].weight) * o.homes[p].length;
            return if (left != right) left > right else p < q;
        }

        pub fn swap(o: @This(), x: usize, y: usize) void {
            mem.swap(u32, &o.order[x].block, &o.order[y].block);
        }
    };
    std.sort.heapContext(0, count, Order{ .homes = homes, .order = homes[0..count] });
    var paid: u32 = 0;
    for (0..count) |n| {
        const h = &homes[homes[n].block];
        for (bank.order) |r| {
            if (bank.saved(r) and paid & @as(u32, 1) << r == 0 and h.gain <= price) continue;
            const line = given.line(r);
            var at = h.spans;
            while (at != NONE) : (at = s.spans.items[at].next) {
                if (!freeOn(line, s.spans.items[at].from, s.spans.items[at].to)) break;
            } else {
                at = h.spans;
                while (at != NONE) : (at = s.spans.items[at].next) {
                    fill(line, s.spans.items[at].from, s.spans.items[at].to);
                }
                h.register = r;
                paid |= @as(u32, 1) << r;
                break;
            }
        }
    }
}

fn usual(a: Allocator, f: *const Function) ![]u32 {
    return ssa.frequency.run(a, f, u32, &.{}, ssa.frequency.marked);
}

/// Two accumulators that swap in a loop of `rounds`, then a call that the caller may leave out.
fn accumulate(a: Allocator, call: bool) !Function {
    var b = try ssa.SsaBuilder.init(a, "accumulate", &.{ .ptr, .u64 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    const rounds = try b.param(1);
    try b.writeVar(0, entry, try b.load128(.u8x16, p, 0));
    try b.writeVar(1, entry, try b.load128(.u8x16, p, 16));
    try b.writeVar(2, entry, rounds);
    try b.jump(head);
    b.switchToBlock(head);
    const x = try b.readVar(0, head);
    const y = try b.readVar(1, head);
    try b.writeVar(0, head, y);
    try b.writeVar(1, head, try b.v128(.vadd_u8x16, x, y));
    const left = try b.sub(try b.readVar(2, head), try b.constU64(1));
    try b.writeVar(2, head, left);
    try b.branch(left, head, exit);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    if (call) _ = try b.call(0, .void, &.{p});
    try b.store128(p, try b.readVar(0, exit), 0);
    try b.store128(p, try b.readVar(1, exit), 16);
    try b.ret(NONE);
    return b.finish();
}

test "vector values that go round a loop and swap have registers, and none across a call" {
    const t = testing;
    for ([_]bool{ false, true }) |call| {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const source = try accumulate(a, call);
        const f = (try lower(a, &source)).?;
        try ssa.validateFunc(a, &f, null);
        const counts = try a.alloc(u32, f.insts.len);
        @memset(counts, 0);
        for (f.insts.items(.op), 0..) |op, i| {
            if (op == .vector) {
                for (f.callArgsOf(@intCast(i))) |v| {
                    counts[v] += 1;
                }
            }
        }
        const regs = (try registers(a, &f, counts, try usual(a, &f))).registers;
        var held: usize = 0;
        var kept: usize = 0;
        for (f.insts.items(.op), 0..) |op, i| {
            if (op == .stack_alloc) {
                if (regs[i] == 0) {
                    kept += 1;
                } else {
                    held += 1;
                }
            }
            if (op != .vector) continue;
            // No instruction may write the register of another home that is still to be read: the two phis
            // are live together, so they never share one.
            const args = f.callArgsOf(@intCast(i));
            if (args.len == 3 and regs[args[0]] != 0) try t.expect(regs[args[0]] != regs[args[1]]);
        }
        try t.expect(held != 0);
        try t.expectEqual(call, kept != 0);
    }
}

test "who leaves a loop reads what the next turn would read, without a copy in each turn" {
    try expectSharedExit(true);
    try expectSharedExit(false);
}

fn expectSharedExit(can_skip: bool) !void {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // A loop that can be skipped has another phi on exit. Otherwise the
    // exit reads the sum itself, keeping it live across the backedge copy.
    var b = try ssa.SsaBuilder.init(a, "leave", &.{ .ptr, .u64 }, .void);
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    const n = try b.param(1);
    try b.writeVar(0, entry, try b.load128(.u8x16, p, 0));
    try b.writeVar(1, entry, n);
    if (can_skip) try b.branch(n, head, done) else try b.jump(head);
    b.switchToBlock(head);
    const sum = try b.readVar(0, head);
    const left = try b.sub(try b.readVar(1, head), try b.constU64(1));
    try b.writeVar(1, head, left);
    try b.writeVar(0, head, try b.v128(.vadd_u8x16, sum, try b.load128(.u8x16, try b.gep(p, left, 16), 0)));
    try b.branch(left, head, done);
    try b.sealBlock(head);
    try b.sealBlock(done);
    b.switchToBlock(done);
    try b.store128(p, try b.readVar(0, done), 0);
    try b.ret(NONE);
    const source = try b.finish();
    const f = (try lower(a, &source)).?;
    const regs = (try registers(a, &f, try useCounts(a, &f), try usual(a, &f))).registers;
    const turn = f.blocks.items[head];
    for (turn.inst_start..turn.inst_end) |i| {
        if (f.insts.items(.op)[i] == .vector) {
            const args = f.callArgsOf(@intCast(i));
            const op = ssa.VectorOp.decode(f.insts.items(.aux)[i]).?;
            if (op == .vload128 and f.insts.items(.op)[args[0]] == .stack_alloc) {
                try t.expect(regs[args[0]] != 0);
                try t.expectEqual(regs[args[0]], regs[args[1]]);
            }
        }
    }
}

test "a choice by a mask is one instruction, unless somebody reads what it was made of" {
    const t = testing;
    for (0..8) |order| {
        for ([_]bool{ false, true }) |shared| {
            var arena: heap.ArenaAllocator = .init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var b = try ssa.SsaBuilder.init(a, "choose", &.{.ptr}, .void);
            defer b.deinit();
            const entry = try b.createBlock();
            try b.sealBlock(entry);
            b.switchToBlock(entry);
            const p = try b.param(0);
            const m = try b.load128(.u8x16, p, 0);
            const x = try b.load128(.u8x16, p, 16);
            const y = try b.load128(.u8x16, p, 32);
            const apart = if (order & 1 == 0) try b.v128(.vxor128, x, y) else try b.v128(.vxor128, y, x);
            const kept = if (order & 2 == 0) try b.v128(.vand128, m, apart) else try b.v128(.vand128, apart, m);
            try b.store128(p, if (order & 4 == 0) try b.v128(.vxor128, y, kept) else try b.v128(.vxor128, kept, y), 48);
            if (shared) try b.store128(p, kept, 64);
            try b.ret(NONE);
            const source = try b.finish();
            const f = (try lower(a, &source)).?;
            try ssa.validateFunc(a, &f, null);
            var picks: usize = 0;
            var others: usize = 0;
            for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
                if (op == .vector) switch (ssa.VectorOp.decode(aux).?) {
                    .vpick128 => picks += 1,
                    .vand128, .vxor128 => others += 1,
                    else => {},
                };
            }
            try t.expectEqual(@as([2]usize, if (shared) .{ 0, 3 } else .{ 1, 0 }), .{ picks, others });
        }
    }
}

test "a choice inside the difference of another leaves whole operands" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "nested", &.{.ptr}, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    try b.sealBlock(entry);
    b.switchToBlock(entry);
    const p = try b.param(0);
    const m = try b.load128(.u8x16, p, 0);
    const x = try b.load128(.u8x16, p, 16);
    const y = try b.load128(.u8x16, p, 32);
    const first = try b.v128(.vxor128, y, try b.v128(.vand128, m, try b.v128(.vxor128, x, y)));
    try b.store128(p, try b.v128(.vxor128, y, try b.v128(.vand128, x, first)), 48);
    try b.ret(NONE);
    const source = try b.finish();
    const f = (try lower(a, &source)).?;
    try ssa.validateFunc(a, &f, null);
    // Everything that is read was written: no operand names an operation that is gone.
    for (f.insts.items(.op), 0..) |op, i| {
        if (op == .vector) for (f.callArgsOf(@intCast(i))) |v| try t.expect(f.insts.items(.op)[v] != .nop);
    }
}

test "instructions of the processor keep their operands in registers round a loop" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Two rounds of SHA-256 a turn, as `sha256h` and `sha256h2` do them: each keeps one half of the state.
    const first: ssa.Encoded = @bitCast(@as(u32, 0x5e004001));
    const second: ssa.Encoded = @bitCast(@as(u32, 0x5e005001));
    var b = try ssa.SsaBuilder.init(a, "rounds", &.{ .ptr, .u64 }, .void);
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    try b.writeVar(0, entry, try b.load128(.u8x16, p, 0));
    try b.writeVar(1, entry, try b.load128(.u8x16, p, 16));
    try b.writeVar(2, entry, try b.param(1));
    const key = try b.load128(.u8x16, p, 32);
    try b.jump(head);
    b.switchToBlock(head);
    const x = try b.readVar(0, head);
    const y = try b.readVar(1, head);
    // The second one wants the old `x` after the first has written over it.
    try b.writeVar(0, head, try b.encoded(first, .u8x16, &.{ x, y, key }));
    try b.writeVar(1, head, try b.encoded(second, .u8x16, &.{ y, x, key }));
    const left = try b.sub(try b.readVar(2, head), try b.constU64(1));
    try b.writeVar(2, head, left);
    try b.branch(left, head, exit);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    try b.store128(p, try b.readVar(0, exit), 0);
    try b.store128(p, try b.readVar(1, exit), 16);
    try b.ret(NONE);
    var m: ssa.Module = .{};
    _ = try m.addFunction(a, try b.finish());
    try ssa.validateModule(a, &m);

    var image = try @import("aarch64.zig").compileModule(a, &m, .native, .native());
    defer image.deinit(a);
    var rounds: usize = 0;
    var memory: usize = 0;
    for (image.words.items[0..image.code_words]) |w| {
        rounds += @intFromBool(w & 0xffe0ec00 == 0x5e004000);
        memory += @intFromBool(w & 0xffb00000 == 0x3d800000);
        memory += 2 * @as(usize, @intFromBool(w & 0xff800000 == 0xad000000));
    }
    // Three loads and two stores, some of them as pairs, all of them outside of the loop.
    try t.expectEqual(2, rounds);
    try t.expectEqual(5, memory);
}

test "a vector that goes round loops within loops keeps its register, however deep they are" {
    const t = testing;
    inline for (.{ 1, 5, 6, 14 }) |deep| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "deep", &.{ .ptr, .u64 }, .void);
        b.switchToBlock(try b.createBlock());
        var heads: [deep]ssa.BlockId = undefined;
        var ends: [deep]ssa.BlockId = undefined;
        for (&heads) |*x| x.* = try b.createBlock();
        for (&ends) |*x| x.* = try b.createBlock();
        const p = try b.param(0);
        const n = try b.param(1);
        try b.writeVar(0, b.current_block, try b.load128(.u8x16, p, 0));
        for (heads) |head| {
            try b.jump(head);
            b.switchToBlock(head);
        }
        const x = try b.readVar(0, b.current_block);
        try b.writeVar(0, b.current_block, try b.v128(.vadd_u8x16, x, x));
        // The innermost one is left first.
        for (0..deep) |k| {
            try b.branch(n, heads[deep - 1 - k], ends[k]);
            b.switchToBlock(ends[k]);
        }
        try b.store128(p, try b.readVar(0, b.current_block), 0);
        try b.ret(NONE);
        for (heads ++ ends) |k| try b.sealBlock(k);
        const f = try b.finish();
        const homes = (try lower(a, &f)).?;
        const given = (try registers(a, &homes, try useCounts(a, &homes), try usual(a, &homes))).registers;
        var held: usize = 0;
        for (given) |r| held += @intFromBool(r != 0);
        try t.expect(held != 0);
    }
}

/// Some that need registers for themselves, and some that need none.
const mixed = [_]ssa.VectorOp{ .vadd_u8x16, .vxor128, .vadd_u32x4, .vmul_u64x2, .vshr_u32x4, .vshl_u8x16, .vsub_u8x16 };

/// Blocks in any order with sums of vectors, words from memory and calls, some of which have a pad.
fn tangle(a: Allocator, random: Random, comptime variables: usize, comptime fixed: usize) !Function {
    var b = try ssa.SsaBuilder.init(a, "tangle", &.{ .ptr, .u64 }, .void);
    var blocks: [9]ssa.BlockId = undefined;
    var pads: [3]ssa.BlockId = undefined;
    for (&blocks) |*x| x.* = try b.createBlock();
    for (&pads) |*x| x.* = try b.createBlock();
    b.switchToBlock(blocks[0]);
    const p = try b.param(0);
    const n = try b.param(1);
    for (0..variables) |v| try b.writeVar(@intCast(v), blocks[0], try b.load128(.u8x16, p, @intCast(16 * v)));
    var known: [fixed]Id = undefined;
    for (&known, 0..) |*x, k| x.* = try b.v128(.vsplat64, try b.constU64(0x0101_0101_0101_0101 * (k + 5)), NONE);
    try b.jump(blocks[1]);
    for (blocks[1..] ++ pads, 1..) |block, at| {
        b.switchToBlock(block);
        const pad = at >= blocks.len;
        const last = block == blocks[blocks.len - 1];
        var here: [variables]Id = undefined;
        for (&here, 0..) |*x, v| x.* = try b.readVar(@intCast(v), block);
        var called = false;
        for (0..random.uintLessThan(usize, 5)) |_| {
            const v = random.uintLessThan(usize, variables);
            called = false;
            switch (random.uintLessThan(u8, 8)) {
                0 => {
                    _ = try b.call(0, .void, &.{p});
                    called = true;
                },
                1 => try b.store128(p, here[v], @intCast(16 * random.uintLessThan(u32, 8))),
                2 => here[v] = try b.load128(.u8x16, p, @intCast(16 * random.uintLessThan(u32, 8))),
                else => here[v] = if (fixed != 0 and random.uintLessThan(u8, 5) < 2)
                    try b.v128(
                        .vadd_u8x16,
                        here[random.uintLessThan(usize, variables)],
                        known[random.uintLessThan(usize, fixed)],
                    )
                else
                    try b.v128(
                        if (variables == 5) .vadd_u8x16 else mixed[random.uintLessThan(usize, mixed.len)],
                        here[random.uintLessThan(usize, variables)],
                        here[random.uintLessThan(usize, variables)],
                    ),
            }
        }
        for (here, 0..) |x, v| try b.writeVar(@intCast(v), block, x);
        if (last) {
            for (here, 0..) |x, v| try b.store128(p, x, @intCast(16 * v));
            try b.ret(NONE);
            continue;
        }
        const next = blocks[1 + random.uintLessThan(usize, blocks.len - 1)];
        // Every block gets to the end some day.
        const on = if (pad) blocks[blocks.len - 1] else blocks[at + 1];
        if (called and random.boolean()) {
            // Where a call throws to begins with what was caught, so no two of them share it.
            const landing = try b.createBlock();
            try b.unwind(on, landing);
            try b.sealBlock(landing);
            b.switchToBlock(landing);
            _ = try b.caught(.catch_all);
            // One goes on as it is, one with a sum.
            if (random.boolean()) {
                try b.writeVar(
                    0,
                    landing,
                    try b.v128(.vadd_u8x16, try b.readVar(1, landing), try b.readVar(2, landing)),
                );
            }
            try b.jump(pads[random.uintLessThan(usize, pads.len)]);
        } else if (next == on) try b.jump(on) else try b.branch(n, next, on);
    }
    for (blocks ++ pads) |k| try b.sealBlock(k);
    return b.finish();
}

/// Goes one way through a function and says what reached memory. A call leaves nothing of a home in a register.
const Trip = struct {
    f: *const Function,
    given: []const u5,
    held: []u64,

    fn name(t: Trip, id: Id) u64 {
        const x = t.f.insts.get(id);
        return switch (x.op) {
            .stack_alloc => t.held[id],
            .const_u64 => x.constVal(),
            .param => 1000 + @as(u64, x.aux),
            .copy, .reinterpret => t.name(x.lhs),
            .add, .gep => std.hash.int(t.name(x.lhs)) +% 3 *% t.name(x.rhs),
            else => 7,
        };
    }

    fn run(t: Trip, seed: u64) !u64 {
        const f = t.f;
        var way: Random.DefaultPrng = .init(seed);
        @memset(t.held, 0);
        var said: u64 = 0;
        var calls: u64 = 0;
        var b: ssa.BlockId = 0;
        for (0..200) |_| {
            const block = f.blocks.items[b];
            for (block.inst_start..block.inst_end) |i| {
                const op = f.insts.items(.op)[i];
                if (loses(op)) {
                    calls += 1;
                    for (t.held, 0..) |*x, slot| {
                        if (slot < t.given.len and t.given[slot] != 0) {
                            x.* = 0xbad0000 + calls;
                        }
                    }
                }
                if (op != .vector) continue;
                const what = ssa.VectorOp.decode(f.insts.items(.aux)[i]).?;
                const args = f.callArgsOf(@intCast(i));
                const copies = what == .vload128 or what == .vstore128;
                var sum: u64 = if (copies) 0 else @backingInt(what);
                for (args, 0..) |id, j| {
                    const how = access(what, j, args.len);
                    if (how == .write) continue;
                    sum = if (copies and how == .read) t.name(id) else std.hash.int(sum *% 31 +% t.name(id));
                }
                for (args, 0..) |id, j| {
                    const how = access(what, j, args.len);
                    if (how == .write or how == .update) t.held[id] = sum;
                }
                for (args) |id| switch (f.insts.items(.op)[id]) {
                    // How often a constant is made is nobody's business.
                    .stack_alloc, .const_u64 => {},
                    else => said = std.hash.int(said +% sum),
                };
            }
            const end = f.terminator(b);
            const edges = end.edges();
            if (end.op == .ret) return said;
            b = if (edges[0] == NONE)
                edges[1]
            else if (edges[1] == NONE)
                edges[0]
            else
                edges[way.random().uintLessThan(usize, 2)];
        }
        return said;
    }
};

test "a vector that lives across calls is what it was, in its register or back from memory" {
    const t = testing;
    var parted: usize = 0;
    var late: usize = 0;
    for (0..400) |seed| {
        errdefer debug.print("program {d}\n", .{seed});
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var prng: Random.DefaultPrng = .init(seed);
        const source = try tangle(a, prng.random(), 5, 0);
        const f = try lower(a, &source) orelse continue;
        const out = try split(a, a, &f, &.{}) orelse continue;
        try ssa.validateFunc(a, &out, null);
        parted += 1;
        const old: Trip = .{
            .f = &f,
            .given = (try registers(a, &f, try useCounts(a, &f), try usual(a, &f))).registers,
            .held = try a.alloc(u64, f.insts.len),
        };
        const new: Trip = .{
            .f = &out,
            .given = (try registers(a, &out, try useCounts(a, &out), try usual(a, &out))).registers,
            .held = try a.alloc(u64, out.insts.len),
        };
        for (0..60) |way| try t.expectEqual(try old.run(way), try new.run(way));
        // One that goes to memory in front of a call and not where it is written.
        for (1..out.insts.len) |i| {
            if (!loses(out.insts.items(.op)[i]) or out.insts.items(.op)[i - 1] != .vector) continue;
            const args = out.callArgsOf(@intCast(i - 1));
            late += @intFromBool(args.len == 2 and
                args[0] < new.given.len and
                args[1] < new.given.len and
                new.given[args[0]] != 0 and
                new.given[args[1]] == 0);
        }
    }
    try t.expect(parted > 40);
    try t.expect(late > 10 and late < 1000);
}

test "a vector of a constant is there wherever it is read, and no make can be left out" {
    const t = testing;
    var moved: usize = 0;
    var missed: usize = 0;
    var loops: usize = 0;
    for (0..400) |seed| {
        errdefer debug.print("program {d}\n", .{seed});
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var prng: Random.DefaultPrng = .init(seed);
        const source = try tangle(a, prng.random(), 5, 3);
        const f = try lower(a, &source) orelse continue;
        const old: Trip = .{ .f = &f, .given = &.{}, .held = try a.alloc(u64, f.insts.len) };
        const out = try constants(a, a, &f, &.{}) orelse continue;
        try ssa.validateFunc(a, &out, null);
        moved += 1;
        const new: Trip = .{
            .f = &out,
            .given = (try registers(a, &out, try useCounts(a, &out), try usual(a, &out))).registers,
            .held = try a.alloc(u64, out.insts.len),
        };
        for (0..60) |way| try t.expectEqual(try old.run(way), try new.run(way));
        const last = try split(a, a, &out, &.{}) orelse out;
        const both: Trip = .{
            .f = &last,
            .given = (try registers(a, &last, try useCounts(a, &last), try usual(a, &last))).registers,
            .held = try a.alloc(u64, last.insts.len),
        };
        for (0..60) |way| try t.expectEqual(try old.run(way), try both.run(way));

        var v = (try survey(a, &f, try useCounts(a, &f))).?;
        var l = (try Late.init(a, &f, &v, &.{})).?;
        for (l.fills) |x| if (x.at != NONE) try l.place(x);
        for (l.makes.items) |m| loops += @intFromBool(m.at == Late.last(&f, f.blocks.items[l.owner[m.at]]));
        if (l.makes.items.len == 0) continue;
        _ = l.makes.swapRemove(seed % l.makes.items.len);
        const less = try l.apply(a);
        const wrong: Trip = .{
            .f = &less,
            .given = (try registers(a, &less, try useCounts(a, &less), try usual(a, &less))).registers,
            .held = try a.alloc(u64, less.insts.len),
        };
        missed += for (0..60) |way| {
            if (try old.run(way) != try wrong.run(way)) break 1;
        } else 0;
    }
    try t.expect(moved > 200);
    try t.expect(loops > 40);
    // A make on a way that no trip took is not missed, nor one behind another on most ways.
    try t.expect(2 * missed > moved);
}

/// A module whose second function is `tangle`. It calls the first one.
fn tangled(a: Allocator, seed: u64, comptime variables: usize) !ssa.Module {
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "called", &.{.ptr}, .void);
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    _ = try b.param(0);
    try b.ret(NONE);
    _ = try m.addFunction(a, try b.finish());
    var prng: Random.DefaultPrng = .init(seed);
    _ = try m.addFunction(a, try tangle(a, prng.random(), variables, 0));
    return m;
}

test "more vectors than registers use all registers, and the proof finds each where it has to be" {
    const t = testing;
    var seen: u32 = 0;
    inline for (.{ 12, 24, 40 }) |variables| {
        for (0..40) |seed| {
            errdefer debug.print("{d} vectors, program {d}\n", .{ variables, seed });
            var arena: heap.ArenaAllocator = .init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            const m = try tangled(a, seed, variables);
            const f = try lower(a, &m.functions.items[1]) orelse continue;
            for ((try registers(a, &f, try useCounts(a, &f), try usual(a, &f))).registers) |r| seen |= @as(u32, 1) << r;
            // Its own check refuses a wrong one. Without a personality a landing pad has no table.
            var out = @import("aarch64.zig").compileModule(a, &m, .native, .native()) catch |err| {
                try t.expectEqual(error.NoUnwindTables, err);
                continue;
            };
            out.deinit(a);
        }
    }
    // Bit 0 stands for memory, and nobody gets v1.
    try t.expectEqual(~@as(u32, 1 << 1), seen);
}

test "a whole vector that a call leaves half of is refused" {
    const t = testing;
    arm.planted = true;
    defer arm.planted = false;
    var refused: usize = 0;
    for (0..20) |seed| {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const m = try tangled(a, seed, 5);
        var out = @import("aarch64.zig").compileModule(a, &m, .native, .native()) catch |err| {
            refused += @intFromBool(err == error.WrongAllocation);
            continue;
        };
        out.deinit(a);
    }
    try t.expect(refused > 5);
}

test "x86_64 vector homes use xmm4..xmm15 on both ABIs and verify with regalloc_check" {
    const t = testing;
    const x86 = @import("x86_64.zig");
    const x86_vecs = @import("x86_64/vector_registers.zig");
    for ([_]struct { bank: Bank, mode: x86.CodegenMode }{
        .{ .bank = x86_vecs.sysv, .mode = .native },
        .{ .bank = x86_vecs.win64, .mode = .native_windows },
    }) |cfg| {
        var seen: u32 = 0;
        inline for (.{ 12, 24 }) |variables| {
            for (0..25) |seed| {
                errdefer debug.print("x86_64 {s}: {d} vectors, program {d}\n", .{
                    @tagName(cfg.mode),
                    variables,
                    seed,
                });
                var arena: heap.ArenaAllocator = .init(t.allocator);
                defer arena.deinit();
                const a = arena.allocator();
                const m = try tangled(a, seed, variables);
                const f = try lower(a, &m.functions.items[1]) orelse continue;
                const regs = (try registersFor(cfg.bank, a, &f, try useCounts(a, &f), try usual(a, &f))).registers;
                for (regs) |r| seen |= @as(u32, 1) << r;
                var out = x86.compileModule(a, &m, cfg.mode) catch |err| {
                    try t.expectEqual(error.NoUnwindTables, err);
                    continue;
                };
                out.deinit(a);
            }
        }
        // Bit 0 is memory; xmm0..xmm3 are scratch; xmm4..xmm15 are allocatable.
        try t.expectEqual(@as(u32, 0xfff1), seen);
    }
}

test "x86_64 shares xmm4..xmm15 between vector loops and disjoint high-pressure scalar fp epilogues" {
    const t = testing;
    const a = t.allocator;
    const x86 = @import("x86_64.zig");
    const CpuFeatures = @import("../cpu_features.zig").CpuFeatures;
    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .ssse3 = true, .sse4_1 = true };

    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "vec_loop_then_fp_tree", &.{ .ptr, .ptr, .u64, .f32 }, .f32);
    defer b.deinit();
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u8x16);
    try b.declareVar(2, .u8x16);
    try b.declareVar(3, .u8x16);
    try b.declareVar(4, .u8x16);
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    const pa = try b.param(0);
    const pb = try b.param(1);
    const n = try b.param(2);
    // Scalar float live ACROSS the vector loop: must never be clobbered by any YMM home.
    const bias = try b.param(3);
    const zero_v = try b.v128(.vsplat64, try b.constU64(0), NONE);
    try b.writeVar(0, entry, try b.constU64(0));
    inline for (1..5) |v| try b.writeVar(v, entry, zero_v);
    try b.jump(head);

    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const acc0 = try b.readVar(1, head);
    const acc1 = try b.readVar(2, head);
    const acc2 = try b.readVar(3, head);
    const acc3 = try b.readVar(4, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);

    b.switchToBlock(body);
    try b.sealBlock(body);
    const ca = try b.gep(pa, i, 64);
    const cb = try b.gep(pb, i, 64);
    const m0 = try b.v128(.vmul_f32x4, try b.load128(.u32x4, ca, 0), try b.load128(.u32x4, cb, 0));
    const m1 = try b.v128(.vmul_f32x4, try b.load128(.u32x4, ca, 16), try b.load128(.u32x4, cb, 16));
    const m2 = try b.v128(.vmul_f32x4, try b.load128(.u32x4, ca, 32), try b.load128(.u32x4, cb, 32));
    const m3 = try b.v128(.vmul_f32x4, try b.load128(.u32x4, ca, 48), try b.load128(.u32x4, cb, 48));
    try b.writeVar(1, body, try b.v128(.vadd_f32x4, acc0, m0));
    try b.writeVar(2, body, try b.v128(.vadd_f32x4, acc1, m1));
    try b.writeVar(3, body, try b.v128(.vadd_f32x4, acc2, m2));
    try b.writeVar(4, body, try b.v128(.vadd_f32x4, acc3, m3));
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);

    // Epilogue creates 8 simultaneously-live scalar f32 sums (occupying xmm4..xmm11 after the loop).
    b.switchToBlock(exit);
    try b.sealBlock(exit);
    const mask32 = try b.constU64(0xffff_ffff);
    const sh32 = try b.constU64(32);
    const vecs = [4]Id{ acc0, acc1, acc2, acc3 };
    var lanes: [16]Id = undefined;
    for (vecs, 0..) |v, k| {
        const w0 = try b.v128(.vword0, v, NONE);
        const w1 = try b.v128(.vword1, v, NONE);
        lanes[4 * k + 0] = try b.reinterpret(try b.bitAnd(w0, mask32), .f32);
        lanes[4 * k + 1] = try b.reinterpret(try b.lsr(w0, sh32), .f32);
        lanes[4 * k + 2] = try b.reinterpret(try b.bitAnd(w1, mask32), .f32);
        lanes[4 * k + 3] = try b.reinterpret(try b.lsr(w1, sh32), .f32);
    }
    var pair_sums: [8]Id = undefined;
    for (0..8) |k| pair_sums[k] = try b.fadd(lanes[k], lanes[k + 8]);
    var quad_sums: [4]Id = undefined;
    for (0..4) |k| quad_sums[k] = try b.fadd(pair_sums[k], pair_sums[k + 4]);
    const final_sum = try b.fadd(
        bias,
        try b.fadd(try b.fadd(quad_sums[0], quad_sums[2]), try b.fadd(quad_sums[1], quad_sums[3])),
    );
    try b.ret(final_sum);

    const fid = try m.addFunction(a, try b.finish());
    const host = CpuFeatures.native();
    inline for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        // compileModuleFor runs full regalloc_check translation validation automatically.
        var code = try x86.compileModuleFor(a, &m, mode, avx2_cpu);
        defer code.deinit(a);
        const bytes = code.functionBytes(fid);
        // Zero YMM stack spills inside the compiled loop: confirm 256-bit vaddps/vmulps are emitted
        // and regalloc_check passed with live-across `bias` + 8-wide scalar epilogue.
        const dec = @import("x86_64/regalloc_decode.zig").Decoder{ .code = bytes };
        var pos: u32 = 0;
        var ymm_ops: usize = 0;
        var ymm_spills: usize = 0;
        while (pos < bytes.len) {
            const s = dec.decode(pos).?;
            const is_ymm = (bytes[pos] == 0xc5 and (bytes[pos + 1] & 4) != 0) or
                (bytes[pos] == 0xc4 and (bytes[pos + 2] & 4) != 0);
            if (is_ymm) {
                ymm_ops += 1;
                if ((s.kind == .load or s.kind == .store) and s.base == 4) ymm_spills += 1;
            }
            pos = s.next;
        }
        try t.expect(ymm_ops >= 6);
        try t.expectEqual(@as(usize, 0), ymm_spills);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            if (host.avx and host.avx2) {
                var arena = try @import("jit.zig").JitArena.load(a, &code);
                defer arena.deinit();
                const abi: std.lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const runFn = try arena.getFn(
                    *const fn ([*]const f32, [*]const f32, u64, f32) callconv(abi) f32,
                    fid,
                );
                var va: [32]f32 = undefined;
                var vb: [32]f32 = undefined;
                for (0..32) |k| {
                    va[k] = @as(f32, @floatFromInt(k + 1)) * 0.25;
                    vb[k] = @as(f32, @floatFromInt(32 - k)) * 0.5;
                }
                var exp_acc: [16]f32 = @splat(0.0);
                for (0..2) |c| {
                    for (0..16) |k| exp_acc[k] += va[c * 16 + k] * vb[c * 16 + k];
                }
                for (0..8) |k| exp_acc[k] += exp_acc[k + 8];
                for (0..4) |k| exp_acc[k] += exp_acc[k + 4];
                const expected: f32 = 13.5 + ((exp_acc[0] + exp_acc[2]) + (exp_acc[1] + exp_acc[3]));
                const got = runFn(&va, &vb, 2, 13.5);
                try t.expectEqual(@as(u32, @bitCast(expected)), @as(u32, @bitCast(got)));
            }
        }
    }
}
