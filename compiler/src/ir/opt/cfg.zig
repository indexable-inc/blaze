const std = @import("std");
const Trace = @import("../explain.zig").Trace;
const ssa = @import("../ssa/mod.zig");
const A = std.mem.Allocator;
const Function = ssa.Function;
const Inst = ssa.Inst;
const NONE = ssa.NONE;
const mem = std.mem;
const testing = std.testing;

/// Lets a callee that cannot unwind return without its landing pad. The caller of this rebuilds
/// the predecessors, which leaves the pad unreachable.
pub fn dropPad(f: *Function, call: usize) void {
    std.debug.assert(f.unwinds(call));
    f.insts.items(.op)[call + 1] = .jump;
    f.insts.items(.rhs)[call + 1] = NONE;
}

/// Whether a function of the C library returns whatever happens. It calls nothing of the program, so no panic starts
/// below it.
pub fn returns(symbol: []const u8) bool {
    return library.has(symbol);
}

/// Preserve the contract of the default allocator through its imported C primitive.
/// A direct foreign call or a call in a custom allocator has no such permission.
pub fn heapOrigin(m: *const ssa.Module, role: ssa.SystemHeap, body: []Inst) void {
    if (role == .unknown) return;
    for (body) |*x| {
        if (x.op != .extern_addr or x.lhs >= m.extern_syms.items.len) continue;
        if (library.get(m.extern_syms.items[x.lhs]) == role) x.rhs = @backingInt(role);
    }
}

const library = std.StaticStringMap(ssa.SystemHeap).initComptime(.{
    .{ "memcpy", .unknown },         .{ "memmove", .unknown },       .{ "memset", .unknown },
    .{ "memcmp", .unknown },         .{ "bcmp", .unknown },          .{ "memchr", .unknown },
    .{ "memrchr", .unknown },        .{ "strlen", .unknown },        .{ "malloc", .allocate },
    .{ "calloc", .unknown },         .{ "realloc", .unknown },       .{ "reallocf", .unknown },
    .{ "posix_memalign", .unknown }, .{ "aligned_alloc", .unknown }, .{ "free", .release },
});

/// No call has a landing pad any more: a panic ends the program and nothing is cleaned up on its way. The program then
/// does something else when it panics, so this only measures what landing pads cost.
pub fn dropPads(a: A, m: *ssa.Module) !void {
    for (m.functions.items) |*f| {
        const ops = f.insts.items(.op);
        if (mem.findScalar(ssa.Op, ops, .unwind) == null) continue;
        for (0..ops.len) |i| if (f.unwinds(i)) dropPad(f, i);
        try rebuildPreds(a, f);
        _ = try simplify(a, f, a, null);
    }
}

pub fn rebuildPreds(a: A, f: *Function) !void {
    const blocks = f.blocks.items;
    for (blocks) |*b| b.preds_len = 0;
    for (blocks) |b| {
        for (f.insts.get(b.inst_end - 1).edges()) |dst| {
            if (dst != NONE) blocks[dst].preds_len += 1;
        }
    }
    var total: u32 = 0;
    for (blocks) |*b| {
        b.preds_start = total;
        total += b.preds_len;
        b.preds_len = 0;
    }
    try f.block_preds.resize(a, total);
    for (blocks, 0..) |b, i| {
        for (f.insts.get(b.inst_end - 1).edges()) |dst| {
            if (dst == NONE) continue;
            const d = &blocks[dst];
            f.block_preds.items[d.preds_start + d.preds_len] = @intCast(i);
            d.preds_len += 1;
        }
    }
}

pub const Edge = struct { from: ssa.BlockId, to: ssa.BlockId };

/// Whether `split` can give the edge a block. A landing pad takes what the unwinder left in registers, so nothing goes
/// before that.
pub fn splits(f: *const Function, edge: Edge) bool {
    const x = f.terminator(edge.from);
    return switch (x.op) {
        .jump => true,
        .branch, .unwind => x.rhs != x.aux and (x.op == .branch or x.aux == edge.to),
        else => false,
    };
}

/// Each edge from `from` to `old` goes to `new`, in the terminator alone. The predecessors and phis of both blocks
/// are left to the caller.
pub fn retarget(f: *Function, from: ssa.BlockId, old: ssa.BlockId, new: ssa.BlockId) void {
    const id = f.blocks.items[from].inst_end - 1;
    var x = f.insts.get(id);
    var moved = false;
    for (x.targets()) |target| {
        const to = target orelse continue;
        if (to.* != old) continue;
        to.* = new;
        moved = true;
    }
    std.debug.assert(moved);
    f.insts.set(id, x);
}

/// A block at the end of the function for what happens only on this edge.
pub fn split(a: A, f: *Function, edge: Edge) !ssa.BlockId {
    return insert(a, f, edge, &.{});
}

fn insert(a: A, f: *Function, edge: Edge, code: []const ssa.Inst) !ssa.BlockId {
    std.debug.assert(splits(f, edge));
    const new: ssa.BlockId = @intCast(f.blocks.items.len);
    const start: u32 = @intCast(f.insts.len);
    try f.insts.append(a, .{ .op = .block, .ty = .void, .aux = new });
    for (code) |x| try f.insts.append(a, x);
    try f.insts.append(a, .{ .op = .jump, .ty = .void, .aux = edge.to });
    const preds: u32 = @intCast(f.block_preds.items.len);
    try f.block_preds.append(a, edge.from);
    try f.blocks.append(a, .{
        .inst_start = start,
        .inst_end = @intCast(f.insts.len),
        .preds_start = preds,
        .preds_len = 1,
    });
    retarget(f, edge.from, edge.to, new);
    renamePred(f, edge.to, edge.from, new);
    return new;
}

/// Some operands, such as the mask of `vshuf_u32x4`, must be constants and not phis. So each constant of `blocks`, a
/// loop that only `edge` enters, that is used behind the loop gets a copy on the way into it, and the uses there read
/// that one. The copies have a block of their own, as nothing may stand between a call and its `unwind`. Returns where
/// the loop is entered from now.
pub fn constantsBefore(a: A, f: *Function, scratch: A, edge: Edge, blocks: []const ssa.BlockId) !ssa.BlockId {
    const start: u32 = @intCast(f.insts.len);
    // A constant of the loop has itself here until a use behind the loop needs a copy.
    const copies = try scratch.alloc(ssa.ValueId, start);
    @memset(copies, NONE);
    for (blocks) |b| {
        const info = f.blocks.items[b];
        for (info.inst_start..info.inst_end) |i| {
            if (f.insts.items(.op)[i] == .const_u64) copies[i] = @intCast(i);
        }
    }
    var code: std.ArrayList(ssa.Inst) = .empty;
    for (f.blocks.items, 0..) |info, b| {
        if (mem.findScalar(ssa.BlockId, blocks, @intCast(b)) != null) continue;
        for (info.inst_start + 1..info.inst_end) |i| {
            var inputs = f.operands(i);
            while (inputs.next()) |input| {
                const v = input.value;
                if (v >= start or copies[v] == NONE) continue;
                if (copies[v] == v) {
                    try code.append(scratch, f.insts.get(v));
                    // Behind the `block` that `insert` writes first.
                    copies[v] = start + @as(u32, @intCast(code.items.len));
                }
                input.set(f, @intCast(i), copies[v]);
            }
        }
    }
    return if (code.items.len == 0) edge.from else insert(a, f, edge, code.items);
}

/// The edge that came to `b` from `old` comes from `new`, with the same values.
pub fn renamePred(f: *Function, b: ssa.BlockId, old: ssa.BlockId, new: ssa.BlockId) void {
    const to = f.blocks.items[b];
    for (f.block_preds.items[to.preds_start..][0..to.preds_len]) |*p| {
        if (p.* == old) p.* = new;
    }
    var phi = to.inst_start + 1;
    while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
        const x = f.insts.get(phi);
        for (f.phi_incomings.items[x.lhs..][0..x.rhs]) |*inc| {
            if (inc.block == old) inc.block = new;
        }
    }
}

/// Takes out each branch that only says what the front end proved. Nothing else reads a proof after this.
pub fn trust(a: A, f: *Function) !bool {
    var changed = false;
    for (f.blocks.items) |b| {
        const t = f.insts.get(b.inst_end - 1);
        if (t.op != .branch) continue;
        const to = if (away(f, t.aux)) t.rhs else if (away(f, t.rhs)) t.aux else continue;
        f.insts.set(b.inst_end - 1, .{ .op = .jump, .ty = .void, .aux = to });
        changed = true;
    }
    if (changed) try rebuildPreds(a, f);
    return changed;
}

fn away(f: *const Function, id: u32) bool {
    const b = f.blocks.items[id];
    if (b.inst_end != b.inst_start + 2) return false;
    const t = f.insts.get(b.inst_end - 1);
    return t.op == .trap and t.aux == ssa.proved_away;
}

fn fold(f: *const Function, t: Inst) Inst {
    if (t.op != .branch) return t;
    if (t.rhs == t.aux) return .{ .op = .jump, .ty = .void, .aux = t.aux };
    if (t.lhs >= f.insts.len or f.insts.items(.op)[t.lhs] != .const_u64) return t;
    return .{ .op = .jump, .ty = .void, .aux = if (f.insts.get(t.lhs).constVal() != 0) t.rhs else t.aux };
}

/// Only a jump, to a block that does not ask where it was entered from. A landing pad starts with `caught`, so it
/// is none of these.
fn trampoline(f: *const Function, id: u32, t: Inst) bool {
    const b = f.blocks.items[id];
    if (id == 0 or b.inst_end != b.inst_start + 2 or t.op != .jump or t.aux == id) return false;
    return f.insts.items(.op)[f.blocks.items[t.aux].inst_start + 1] != .phi;
}

/// What each block ends with once every branch that is decided is a jump and every edge skips the trampolines.
/// Compresses each chain once. A cycle of trampolines becomes one block that jumps to itself.
fn terminators(f: *const Function, terms: []Inst, dest: []u32, path: []u32) void {
    const visiting = NONE - 1;
    for (terms, 0..) |*t, i| {
        t.* = fold(f, f.insts.get(f.blocks.items[i].inst_end - 1));
        dest[i] = if (trampoline(f, @intCast(i), t.*)) NONE else @intCast(i);
    }
    for (0..terms.len) |i| {
        var cur: u32 = @intCast(i);
        var len: usize = 0;
        while (dest[cur] == NONE) {
            dest[cur] = visiting;
            path[len] = cur;
            len += 1;
            cur = terms[cur].aux;
        }
        const target = if (dest[cur] == visiting) cur else dest[cur];
        for (path[0..len]) |id| dest[id] = target;
    }
    for (terms) |*t| {
        for (t.targets()) |target| {
            if (target) |id| {
                id.* = dest[id.*];
            }
        }
        t.* = fold(f, t.*);
    }
}

/// Edges into each block that an entered block has. The call of the function is one into its first block.
fn countEntries(terms: []const Inst, entries: []u32, stack: []u32) void {
    @memset(entries, 0);
    entries[0] = 1;
    stack[0] = 0;
    var depth: usize = 1;
    while (depth != 0) {
        depth -= 1;
        for (terms[stack[depth]].edges()) |dst| {
            if (dst == NONE) continue;
            entries[dst] += 1;
            if (entries[dst] != 1) continue;
            stack[depth] = dst;
            depth += 1;
        }
    }
}

/// The block that runs exactly when `id` has, and so belongs to its end.
fn continuation(terms: []const Inst, entries: []const u32, id: u32) ?u32 {
    const t = terms[id];
    return if (t.op == .jump and entries[t.aux] == 1) t.aux else null;
}

/// Numbers the blocks that stay, in their order, and returns them. One that joins another has the other's number.
fn number(terms: []const Inst, entries: []const u32, ids: []u32, kept: []u32) []const u32 {
    const joins = 0;
    @memset(ids, NONE);
    for (entries, 0..) |count, i| {
        if (count == 0) continue;
        if (continuation(terms, entries, @intCast(i))) |next| ids[next] = joins;
    }
    var len: u32 = 0;
    for (entries, 0..) |count, i| {
        if (count == 0 or ids[i] != NONE) continue;
        kept[len] = @intCast(i);
        len += 1;
    }
    for (kept[0..len], 0..) |first, id| {
        var block: ?u32 = first;
        while (block) |b| : (block = continuation(terms, entries, b)) ids[b] = @intCast(id);
    }
    return kept[0..len];
}

/// Decides branches on constants, skips blocks that only jump, joins a block to the only one that jumps to it, and
/// drops what nothing enters. The predecessors may be stale: this reads none and leaves them right. False: nothing
/// changed. Joined blocks are a change too, because a stored value is forwarded only within its block.
pub fn simplify(a: A, f: *Function, scratch: A, trace: ?*Trace) !bool {
    if (trace) |t| try t.record(f, "untracked");
    const n = f.blocks.items.len;
    if (n == 0) return false;
    const terms = try scratch.alloc(Inst, n);
    defer scratch.free(terms);
    const words = try scratch.alloc(u32, 3 * n + f.insts.len);
    defer scratch.free(words);
    const entries = words[0..n];
    const ids = words[n..][0..n];
    const kept_room = words[2 * n ..][0..n];
    const values = words[3 * n ..];
    terminators(f, terms, ids, values);
    countEntries(terms, entries, kept_room);
    const kept = number(terms, entries, ids, kept_room);
    if (kept.len == n) {
        for (terms, f.blocks.items) |t, b| {
            if (!std.meta.eql(t, f.insts.get(b.inst_end - 1))) break;
        } else return false;
    }
    @memset(values, NONE);

    var out = f.emptyBody();
    errdefer out.deinit(a);
    try out.insts.ensureTotalCapacity(a, f.insts.len);
    var move: Move = .{ .a = a, .from = f, .to = &out, .terms = terms, .ids = ids, .values = values };
    defer move.copies.deinit(scratch);
    for (kept) |first| {
        const start: u32 = @intCast(out.insts.len);
        out.insts.appendAssumeCapacity(.{
            .op = .block,
            .ty = .void,
            .lhs = f.insts.items(.lhs)[f.blocks.items[first].inst_start],
            .aux = ids[first],
        });
        values[f.blocks.items[first].inst_start] = start;
        var block = first;
        while (continuation(terms, entries, block)) |next| : (block = next) try move.body(scratch, block, false);
        try move.body(scratch, block, true);
        try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });
    }
    ssa.remap.values(&out, values);
    try rebuildPreds(a, &out);
    if (trace) |t| try t.mapped(&out, values, ids, "cfg");
    f.deinit(a);
    f.* = out;
    return true;
}

/// Moves the instructions of a function into its smaller self.
const Move = struct {
    a: A,
    from: *const Function,
    to: *Function,
    terms: []const Inst,
    ids: []const u32,
    values: []u32,
    copies: std.ArrayList(u32) = .empty,

    fn body(m: *Move, scratch: A, block: u32, last: bool) !void {
        const b = m.from.blocks.items[block];
        const ops = m.from.insts.items(.op);
        var i = b.inst_start + 1;
        m.copies.clearRetainingCapacity();
        while (ops[i] == .phi) : (i += 1) {
            if (!try m.phi(block, i)) try m.copies.append(scratch, i);
        }
        // Copies come after every phi that stays.
        for (m.copies.items) |p| {
            m.append(p, .{ .op = .copy, .ty = m.from.insts.items(.ty)[p], .lhs = m.values[p] });
        }
        while (i < b.inst_end - 1) : (i += 1) try m.inst(i, m.from.insts.get(i));
        if (last) try m.inst(i, m.terms[block]);
    }

    fn append(m: *Move, old: u32, x: Inst) void {
        m.values[old] = @intCast(m.to.insts.len);
        m.to.insts.appendAssumeCapacity(x);
    }

    /// False: one value comes in on every edge left, and `values` names it by its old number.
    fn phi(m: *Move, block: u32, i: u32) !bool {
        const x = m.from.insts.get(i);
        const b = m.from.blocks.items[block];
        const base: u32 = @intCast(m.to.phi_incomings.items.len);
        var same = true;
        var first: u32 = NONE;
        for (m.from.phiArgsOf(i)) |inc| {
            if (m.ids[inc.block] == NONE) continue;
            // An entered predecessor may have lost just this edge.
            const e = m.terms[inc.block].edges();
            if (e[0] != block and e[1] != block) continue;
            if (first == NONE) first = inc.value;
            same = same and first == inc.value;
            try m.to.phi_incomings.append(m.a, .{ .block = m.ids[inc.block], .value = inc.value });
        }
        if (same and first != NONE and block != 0 and (first < b.inst_start or first >= b.inst_end)) {
            m.to.phi_incomings.items.len = base;
            m.values[i] = first;
            return false;
        }
        m.append(i, .{
            .op = .phi,
            .ty = x.ty,
            .lhs = base,
            .rhs = @intCast(m.to.phi_incomings.items.len - base),
            .aux = m.ids[block],
        });
        return true;
    }

    fn inst(m: *Move, i: u32, old: Inst) !void {
        var x = old;
        for (x.targets()) |target| {
            if (target) |block| {
                block.* = m.ids[block.*];
            }
        }
        switch (x.op.operands()) {
            .arguments, .indirect => {
                const args = m.from.call_args.items[x.lhs..][0..x.rhs];
                x.lhs = @intCast(m.to.call_args.items.len);
                try m.to.call_args.appendSlice(m.a, args);
            },
            .none, .lhs, .pair, .triple => {},
        }
        m.append(i, x);
    }
};

/// Two blocks that differ in nothing but the mark of the trap: behind `proof` one that the front end proved is never
/// entered, behind `check` one that stops the program.
fn twoTraps(a: A, name: []const u8, order: [2]enum { proof, check }) !Function {
    var b = try ssa.SsaBuilder.init(a, name, &.{ .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const index = try b.param(0);
    for (order) |kind| {
        const inside = try b.createBlock();
        const outside = try b.createBlock();
        const length = try b.param(if (kind == .proof) 2 else 1);
        try b.branch(try b.cmp(.cmp_ult, index, length), inside, outside);
        b.switchToBlock(outside);
        if (kind == .proof) try b.never() else try b.trap();
        b.switchToBlock(inside);
    }
    try b.ret(try b.add(index, index));
    return b.finish();
}

/// What the function gives for an index, and null when it stops the program.
fn result(a: A, m: *const ssa.Module, id: ssa.FnId, args: [3]u64) !?u64 {
    var i = ssa.Interp.init(a, m, .{ .fuel = 100 });
    var values: [3]ssa.Interp.Value = undefined;
    for (&values, args) |*v, x| v.* = .{ .word = x };
    const v = i.call(id, &values) catch |err| return if (err == error.Trap) null else err;
    return try v.bits();
}

test "a check stays beside a proof with an equal block, and still stops the program" {
    const t = testing;
    const a = t.allocator;
    for ([_]bool{ false, true }) |whole| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        _ = try m.addFunction(a, try twoTraps(a, "proof first", .{ .proof, .check }));
        _ = try m.addFunction(a, try twoTraps(a, "check first", .{ .check, .proof }));
        if (whole) {
            _ = try @import("driver.zig").optimizeModule(a, &m);
        } else for (m.functions.items) |*f| {
            const traps = mem.countScalar(ssa.Op, f.insts.items(.op), .trap);
            try t.expectEqual(2, traps);
            try t.expect(try trust(a, f));
        }
        try ssa.validateModule(a, &m);
        for (m.functions.items, 0..) |*f, id| {
            // Only the check is left, and it is the one that stops: 5 is behind the length but inside the proof.
            try t.expectEqual(1, mem.countScalar(ssa.Op, f.insts.items(.op), .branch));
            try t.expectEqual(6, try result(a, &m, @intCast(id), .{ 3, 4, 9 }));
            try t.expectEqual(null, try result(a, &m, @intCast(id), .{ 5, 4, 9 }));
        }
    }
}

test "every operation with a list of operands keeps it when its block joins another" {
    const a = testing.allocator;
    for (std.enums.values(ssa.Op)) |op| {
        switch (op.operands()) {
            .arguments, .indirect => {},
            .none, .lhs, .pair, .triple => continue,
        }
        var f: Function = .{ .name = "joined" };
        defer f.deinit(a);
        const insts = [_]Inst{
            .{ .op = .block, .ty = .void },
            Inst.makeConst(.u64, 7),
            .{ .op = .jump, .ty = .void, .aux = 1 },
            .{ .op = .block, .ty = .void, .aux = 1 },
            Inst.makeConst(.u64, 9),
            .{ .op = op, .ty = .u64, .lhs = 1, .rhs = 2, .aux = 1 },
            .{ .op = .ret, .ty = .void, .lhs = 5 },
        };
        for (insts) |x| try f.insts.append(a, x);
        try f.blocks.appendSlice(a, &.{ .{ .inst_start = 0, .inst_end = 3 }, .{ .inst_start = 3, .inst_end = 7 } });
        // The first belongs to nobody, so a list left where it was is seen.
        try f.call_args.appendSlice(a, &.{ 4, 1, 4 });
        try testing.expect(try simplify(a, &f, a, null));
        try testing.expectEqual(1, f.blocks.items.len);
        const at = mem.findScalar(ssa.Op, f.insts.items(.op), op).?;
        const args = f.callArgsOf(at);
        try testing.expectEqual(2, args.len);
        for (args, [_]u64{ 7, 9 }) |v, want| try testing.expectEqual(want, f.constValueAt(v));
    }
}

test "functions that differ only in the mark of a trap stay two" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    for ([_]bool{ false, true, false }) |proved| {
        var b = try ssa.SsaBuilder.init(a, "trap", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const inside = try b.createBlock();
        const outside = try b.createBlock();
        const x = try b.param(0);
        try b.branch(x, inside, outside);
        b.switchToBlock(outside);
        if (proved) try b.never() else try b.trap();
        b.switchToBlock(inside);
        try b.ret(x);
        _ = try m.addFunction(a, try b.finish());
    }
    const folded = try @import("poly_dedup.zig").deduplicateModule(a, &m, .{});
    defer folded.deinit(a);
    try t.expectEqualSlices(ssa.FnId, &.{ 0, 1, 0 }, folded.aliases);
}
