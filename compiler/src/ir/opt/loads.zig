//! A load is what the same address held at an earlier load or store on every way here, if nothing that may write there
//! ran in between. A load of a constant is the constant.
//!
//! Every write makes a new version of all memory. A load goes back from the version it sees to the last write that can
//! change its bytes, or to the last block where different ones of those meet. Two loads that arrive at the same one
//! read the same value, if one of them is on every way to the other: whatever was written after it was elsewhere.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Plan = @import("rewrite.zig");
const EscapeScan = @import("store_forward.zig").EscapeScan;
const Access = memory_ssa.Access;
const Place = memory_ssa.Place;
const Private = memory_ssa.Private;
const zeroExtended = memory_ssa.zeroExtended;
const Address = @import("address.zig");
const runs = @import("../passes.zig").runs;
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const heap = std.heap;
const mem = std.mem;
const memory_ssa = @import("memory_ssa.zig");
const enums = std.enums;
const math = std.math;
const debug = std.debug;

/// Which memory there is: the last write, or the block where different ones meet.
const Version = u32;
/// What an input promises not to change.
const always: Version = NONE - 1;

const Memory = struct {
    f: *const F,
    callees: ssa.CalleeFacts,
    module: ?*const ssa.Module,
    tree: *const ssa.DomInfo,
    /// The version that each write replaced, and the one that each block leaves.
    before: []Version,
    out: []Version,
    owner: []Block,
    /// Private objects whose address never escapes: exclusive inputs, local stack slots, and fresh heap allocations.
    private: Private = .{},
    /// The blocks that one search went through.
    seen: []u32,
    epoch: u32 = 0,
    queue: []Block,
    fuel: usize,
    /// Stack slots that only direct loads and stores reach. Nothing else sees them, so they are not part of this
    /// memory.
    own: Bitset,
    /// At the start of each block.
    in: []Version,

    /// The versions are the greatest that agree with every edge. Null when that takes too long to find.
    fn of(f: *F, tree: *const ssa.DomInfo, callees: ssa.CalleeFacts, module: ?*const ssa.Module, scratch: A) !?Memory {
        const order = tree.rpo_order;
        const blocks = f.blocks.items.len;
        var m: Memory = .{
            .f = f,
            .callees = callees,
            .module = module,
            .tree = tree,
            .own = try Bitset.init(scratch, f.insts.len),
            .in = try scratch.alloc(Version, blocks),
            .out = try scratch.alloc(Version, blocks),
            .before = try scratch.alloc(Version, f.insts.len),
            .owner = try scratch.alloc(Block, f.insts.len),
            .seen = try scratch.alloc(u32, blocks),
            .queue = try scratch.alloc(Block, blocks),
            .fuel = 64 * f.insts.len,
        };
        @memset(m.seen, 0);
        for (f.blocks.items, 0..) |info, b| @memset(m.owner[info.inst_start..info.inst_end], @intCast(b));
        EscapeScan.direct(f, m.own);
        const last_write = try scratch.alloc(Version, blocks);
        @memset(m.in, NONE);
        @memset(last_write, NONE);
        @memset(m.out, NONE);
        for (order) |b| {
            const info = f.blocks.items[b];
            for (info.inst_start + 1..info.inst_end) |i| {
                if (m.writes(i)) {
                    last_write[b] = @intCast(i);
                }
            }
        }
        m.in[0] = m.met(0);
        // Each round either changes nothing or finds one more meeting.
        for (0..8) |_| {
            var changed = false;
            for (order[1..]) |b| {
                if (m.in[b] == m.met(b)) continue;
                var one: Version = NONE;
                for (f.predsOf(b)) |p| {
                    const out = if (last_write[p] != NONE) last_write[p] else m.in[p];
                    if (out == NONE or out == one) continue;
                    if (one != NONE) {
                        one = m.met(b);
                        break;
                    }
                    one = out;
                }
                changed = changed or m.in[b] != one;
                m.in[b] = one;
            }
            if (!changed) break;
        } else return null;
        for (order) |b| {
            var version = m.in[b];
            const info = f.blocks.items[b];
            for (info.inst_start + 1..info.inst_end) |i| {
                if (m.writes(i)) {
                    m.before[i] = version;
                    version = @intCast(i);
                }
            }
            m.out[b] = version;
        }
        m.private = try Private.init(scratch, f, callees, module);
        return m;
    }

    /// Whether write `i` may change what `load` reads. Both belong to one activation, and the address of the load
    /// was not made again in between.
    fn touches(m: *const Memory, i: Id, load: Access) bool {
        const x = m.f.insts.get(i);
        if (x.op.isStore() and x.op.accessWidth() != 0) {
            const store = Access.init(m.f, x.lhs, x.aux, x.op.accessWidth());
            // Every address made from a private object leads back to it, so any other one is that of something else.
            if (!Private.sameRoot(m.f, store.origin.from, load.origin.from) and
                (m.private.alone(m.f, store) or m.private.alone(m.f, load))) return false;
            return store.overlapsExact(load, m.f);
        }
        if (x.op != .call and x.op != .call_indirect) return true;
        if (x.op == .call_indirect) {
            // Do not extend dynamically indexed or non-private loads across indirect ABI calls:
            // keeping extra values live across caller-saved clobbers trades a cheap post-call
            // load for spill/reload pairs around the call.
            if (!load.origin.known) return true;
            if (memory_ssa.isReadOnlyLibrary(m.module, m.f, i)) return !m.private.alone(m.f, load);
        }
        if (Access.ofCall(m.f, i, m.callees, m.module)) |written| {
            if (!Private.sameRoot(m.f, written.origin.from, load.origin.from) and
                (m.private.alone(m.f, written) or m.private.alone(m.f, load))) return false;
            return written.overlapsExact(load, m.f);
        }
        if (m.private.alone(m.f, load) and !Private.clobberedByCall(m.f, m.callees, m.module, i, load)) {
            return false;
        }
        return true;
    }

    /// The last version before `start`, or itself, in which the bytes of `load` may be new.
    fn last(m: *Memory, marked: Access, start: Version) Version {
        if (!runs(.disjoint)) return start;
        if (marked.frozen(m.f)) return always;
        var load = marked;
        var made: Block = if ((load.base == .global or load.base == .literal) and load.origin.known)
            0
        else
            m.owner[load.ptr];
        var version = start;
        while (m.fuel != 0) {
            m.fuel -= 1;
            if (version < m.f.insts.len) {
                if (m.touches(version, load)) return version;
                version = m.before[version];
            } else version = m.above(@intCast(version - m.f.insts.len), load, made) orelse {
                // The address of an element is what its parts are, and they may be older than their sum.
                if (Address.of(m.f, load.ptr)) |parts| {
                    const older = m.later(parts);
                    if (older == made) return version;
                    made = older;
                    load.base = .unknown;
                    load.root = load.origin.from;
                    continue;
                }
                // An inlined call marks its borrow anew. Above that the bytes are the same ones, without what it
                // promised.
                const offset = math.cast(u32, load.origin.at) orelse return version;
                if (!load.origin.known or load.origin.from == load.ptr) return version;
                load = .init(m.f, load.origin.from, offset, load.width);
                made = if ((load.base == .global or load.base == .literal) and load.origin.known)
                    0
                else
                    m.owner[load.ptr];
                continue;
            };
        }
        return version;
    }

    /// The one version that all ways into block `b` bring for these bytes. A way back to `b` that does not write
    /// them brings nothing new.
    fn above(m: *Memory, b: Block, load: Access, made: Block) ?Version {
        // Behind the place where the address is made, the same name is an address of an earlier turn.
        if (made == b or !m.tree.dominates(made, b)) return null;
        m.epoch += 1;
        m.seen[b] = m.epoch;
        m.queue[0] = b;
        var count: usize = 1;
        var one: Version = NONE;
        while (count != 0) {
            count -= 1;
            for (m.f.predsOf(m.queue[count])) |p| {
                var version = m.out[p];
                while (version != NONE) {
                    if (m.fuel == 0) return null;
                    m.fuel -= 1;
                    if (version < m.f.insts.len) {
                        if (!m.touches(version, load)) {
                            version = m.before[version];
                            continue;
                        }
                    } else {
                        const c: Block = @intCast(version - m.f.insts.len);
                        if (m.seen[c] == m.epoch) break;
                        // A block on every way to `b` is an answer. Any other one is asked for its own ways in.
                        if (!m.tree.dominates(c, b)) {
                            m.seen[c] = m.epoch;
                            m.queue[count] = c;
                            count += 1;
                            break;
                        }
                    }
                    if (one != NONE and one != version) return null;
                    one = version;
                    break;
                }
            }
        }
        return if (one == NONE) null else one;
    }

    /// The block from which on both parts are what they are. Both are on every way to their sum.
    fn later(m: *const Memory, sum: Address) Block {
        const a = m.owner[sum.parts[0]];
        const b = m.owner[sum.parts[1]];
        return if (m.tree.dominates(a, b)) b else a;
    }

    fn met(m: *const Memory, b: Block) Version {
        return @intCast(m.f.insts.len + b);
    }

    fn writes(m: *const Memory, i: usize) bool {
        const x = m.f.insts.get(i);
        if (x.op.isStore() and x.op.accessWidth() != 0) return x.lhs >= m.f.insts.len or !m.own.get(x.lhs);
        if (x.op == .call and x.aux < m.callees.len) {
            const does = m.callees[x.aux];
            return !does.pure and !does.readonly;
        }
        // What orders memory between threads also lets the writes of others in.
        return x.op.isSideEffecting() and !x.op.isTerminator() or x.op == .atomic_load;
    }
};

/// The address is the value it was made from and a distance, so two pointers to one place are the same.
const Key = struct {
    op: ssa.Op,
    ty: ssa.IrType,
    from: Id,
    at: u64,
    /// The other part of an address that is a sum, and how often it counts.
    other: Id = NONE,
    by: u32 = 0,
    version: Version,

    fn of(f: *const F, op: ssa.Op, ty: ssa.IrType, access: Access, version: Version) Key {
        if (Address.of(f, access.ptr)) |sum|
            return .{
                .op = op,
                .ty = ty,
                .from = sum.parts[0],
                .at = sum.at +% access.offset,
                .other = sum.parts[1],
                .by = sum.scale,
                .version = version,
            };
        if (access.origin.known) {
            if (access.base == .global or access.base == .literal) {
                const seg_base: u64 = f.insts.items(.lhs)[access.origin.from];
                const tag: Id = if (access.base == .global) NONE else NONE - 1;
                return .{ .op = op, .ty = ty, .from = tag, .at = seg_base +% access.origin.at, .version = version };
            }
            return .{ .op = op, .ty = ty, .from = access.origin.from, .at = access.origin.at, .version = version };
        }
        return .{ .op = op, .ty = ty, .from = access.ptr, .at = access.offset, .version = version };
    }
};

fn loadForStore(op: ssa.Op) ?ssa.Op {
    return switch (op) {
        .store8 => .load8,
        .store16 => .load16,
        .store32 => .load32,
        .store64 => .load64,
        .store128 => .load128,
        else => null,
    };
}

/// Whether the store starts at base + index + at. A constant index can already be part of its displacement.
fn startsAt(f: *const F, store: ssa.Inst, base: Id, index: Id, at: u64) bool {
    const input = Address.known(f, index);
    const value = f.insts.get(input.from);
    const offset = at +% input.at;
    if (value.op == .const_u64) {
        const pointer = Address.known(f, store.lhs);
        return pointer.from == base and pointer.at +% store.aux == offset +% value.constVal();
    }
    const sum = Address.of(f, store.lhs) orelse return false;
    if (sum.scale != 1 or sum.at +% store.aux != offset) return false;
    return (sum.parts[0] == base and sum.parts[1] == input.from) or
        (sum.parts[1] == base and sum.parts[0] == input.from);
}

/// The load reads the incoming memory version. On every edge its index phi must name the start
/// of the last write in that predecessor. A wider store gives its low bytes on little-endian targets.
fn forwardJoin(a: A, f: *F, m: *const Memory, plan: *Plan, b: Block, i: Id) !void {
    const load = f.insts.get(i);
    const width = load.op.accessWidth();
    if (load.ty != .u64 or width == 0 or width > 8) return;
    var values: [4]ssa.PhiIncoming = undefined;
    const preds = f.predsOf(b);
    if (preds.len < 2 or preds.len > values.len) return;
    const sum = Address.of(f, load.lhs) orelse return;
    if (sum.scale != 1) return;
    const which: usize = @intFromBool(m.owner[sum.parts[0]] != b);
    const index = sum.parts[which];
    const base = sum.parts[1 - which];
    // A second value defined at the join may itself have a different value on each edge.
    if (m.owner[base] == b or m.owner[index] != b) return;
    const phi = f.insts.get(index);
    if (phi.op != .phi or phi.ty != .u64 or phi.rhs != preds.len) return;
    for (f.phiArgsOf(index), 0..) |input, k| {
        const p = input.block;
        if (m.tree.rpo_num[p] == NONE or m.tree.dominates(b, p)) return;
        const term = f.terminator(p);
        if (term.op != .jump and term.op != .branch) return;
        const last = m.out[p];
        if (last >= f.insts.len or m.owner[last] != p) return;
        const store = f.insts.get(last);
        if (!store.op.isStore() or store.op.accessWidth() < width or store.op.accessWidth() > 8) return;
        if (f.insts.items(.ty)[store.rhs] != .u64 or f.insts.items(.ty)[input.value] != .u64) return;
        if (!startsAt(f, store, base, input.value, sum.at +% load.rhs)) return;
        values[k] = .{ .block = p, .value = store.rhs };
    }

    const at: u32 = @intCast(f.phi_incomings.items.len);
    try f.phi_incomings.appendSlice(a, values[0..preds.len]);
    const word = try plan.emit(.{ .op = .phi, .ty = .u64, .lhs = at, .rhs = phi.rhs, .aux = b });
    try plan.stage(f.blocks.items[b].inst_start + 1, .insert);
    const result = if (width == 8)
        word
    else
        try plan.immediate(.bit_and, word, @as(u64, math.maxInt(u64)) >> @intCast(64 - 8 * width));
    try plan.replace(i, result);
}

/// When `load` reads from `select(c, p, q)` (at optional constant offset `off`), and both `*p` and `*q`
/// already hold dominating values of matching op/type at the current memory version (with no intervening
/// aliasing store), rewrite the load into `select(c, load_p, load_q)` (or `copy` when both arms match).
fn foldLoadSelect(
    f: *F,
    tree: *const ssa.DomInfo,
    m: *Memory,
    held: *const std.AutoHashMapUnmanaged(Key, Held),
    b: Block,
    i: usize,
    x: ssa.Inst,
    version: Version,
) bool {
    const width = x.op.accessWidth();
    if (width == 0 or width > 8 or x.ty.isVector() or x.ty == .u16) return false;
    const ptr = Place.of(f, x.lhs, true);
    if (!ptr.known or ptr.from >= f.insts.len or f.insts.items(.op)[ptr.from] != .select) return false;
    const off = math.cast(u32, ptr.at +% x.rhs) orelse return false;
    const sel = f.insts.get(ptr.from);
    if (sel.ty != .ptr and sel.ty != .u64) return false;
    if (sel.lhs >= f.insts.len or !f.insts.items(.ty)[sel.lhs].isInt()) return false;
    if (sel.rhs >= f.insts.len or sel.aux >= f.insts.len) return false;
    const rhs_ty = f.insts.items(.ty)[sel.rhs];
    const aux_ty = f.insts.items(.ty)[sel.aux];
    if ((rhs_ty != .ptr and rhs_ty != .u64) or (aux_ty != .ptr and aux_ty != .u64)) return false;
    if (m.own.get(sel.rhs) or m.own.get(sel.aux)) return false;
    const access_p: Access = .init(f, sel.rhs, off, width);
    const access_q: Access = .init(f, sel.aux, off, width);
    const hp = held.get(.of(f, x.op, x.ty, access_p, m.last(access_p, version))) orelse return false;
    if (!tree.dominates(hp.block, b) or hp.mask != 0 or hp.value >= f.insts.len) return false;
    if (f.insts.items(.ty)[hp.value] != x.ty) return false;
    const hq = held.get(.of(f, x.op, x.ty, access_q, m.last(access_q, version))) orelse return false;
    if (!tree.dominates(hq.block, b) or hq.mask != 0 or hq.value >= f.insts.len) return false;
    if (f.insts.items(.ty)[hq.value] != x.ty) return false;
    if (hp.value == hq.value) {
        f.insts.set(i, .{ .op = .copy, .ty = x.ty, .lhs = hp.value });
    } else {
        f.insts.set(i, .{ .op = .select, .ty = x.ty, .lhs = sel.lhs, .rhs = hp.value, .aux = hq.value });
    }
    return true;
}

const Held = struct { value: Id, block: Block, mask: u64 = 0 };

/// Leaves a copy, constant or incoming value where the load was.
pub fn run(gpa: A, f: *F, callees: ssa.CalleeFacts, module: ?*const ssa.Module, scratch: A) !bool {
    var arena = heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const a = arena.allocator();
    var loads: usize = 0;
    var has_store = false;
    var first: usize = 0;
    for (f.insts.items(.op), 0..) |op, i| {
        if (op.isStore()) {
            has_store = true;
            if (loads >= 2) break;
        } else if (op.isLoad()) {
            loads += 1;
            if (loads == 1) first = i;
            if (loads == 2 and has_store) break;
        }
    }
    if (loads == 0) return false;
    var changed = if (module) |all| try constants(gpa, f, all, a) else false;
    if (loads == 1 and !has_store) {
        if (changed or f.phi_incomings.items.len < 2) return changed;
        const sum = Address.of(f, f.insts.items(.lhs)[first]) orelse return false;
        const ops = f.insts.items(.op);
        if (ops[sum.parts[0]] != .phi and ops[sum.parts[1]] != .phi) return false;
    }
    const tree = try ssa.computeDominators(a, f);
    var m = try Memory.of(f, &tree, callees, module, a) orelse return changed;
    const order = try a.alloc(Block, tree.rpo_order.len);
    for (tree.rpo_order) |b| order[tree.tin[b]] = b;
    var held: std.AutoHashMapUnmanaged(Key, Held) = .empty;
    var plan: Plan = .{ .a = a, .base = f.insts.len };
    defer plan.deinit();
    const incoming = f.phi_incomings.items.len;
    errdefer f.phi_incomings.shrinkRetainingCapacity(incoming);
    for (order) |b| {
        const info = f.blocks.items[b];
        var version = m.in[b];
        for (info.inst_start + 1..info.inst_end) |i| {
            const x = f.insts.get(i);
            if (m.writes(i)) {
                version = @intCast(i);
                const load_op = loadForStore(x.op) orelse continue;
                const width = load_op.accessWidth();
                const ty = f.insts.items(.ty)[x.rhs];
                const stored = f.insts.get(x.rhs);
                var entry: ?Held = null;
                if (x.op == .store128 or (x.op == .store64 and (ty == .u64 or ty == .ptr or ty == .f64))) {
                    entry = .{ .value = x.rhs, .block = b };
                } else if (x.op == .store32 and ty == .f32) {
                    entry = .{ .value = x.rhs, .block = b };
                } else if (width < 8 and ty == .u64) {
                    if (zeroExtended(f, x.rhs, width)) {
                        entry = .{ .value = x.rhs, .block = b };
                    } else if (stored.op == .const_u64) {
                        const mask = (@as(u64, 1) << @intCast(width * 8)) - 1;
                        entry = .{ .value = x.rhs, .block = b, .mask = mask };
                    }
                }
                if (entry) |e| {
                    try held.put(a, .of(f, load_op, ty, .init(f, x.lhs, x.aux, width), version), e);
                }
                continue;
            }
            if (!x.op.isLoad()) continue;
            if (x.op == .load32 and x.aux != NONE) continue;
            if (x.lhs < f.insts.len and m.own.get(x.lhs)) continue;
            if (foldLoadSelect(f, &tree, &m, &held, b, i, x, version)) {
                changed = true;
                continue;
            }
            const access: Access = .init(f, x.lhs, x.rhs, x.op.accessWidth());
            const slot = try held.getOrPut(a, .of(f, x.op, x.ty, access, m.last(access, version)));
            // Blocks come in the order of the tree, so whoever does not dominate this one dominates none that follows.
            if (slot.found_existing and tree.dominates(slot.value_ptr.block, b)) {
                if (slot.value_ptr.mask != 0) {
                    const bits = f.constValueAt(slot.value_ptr.value) & slot.value_ptr.mask;
                    f.insts.set(i, ssa.Inst.makeConst(x.ty, bits));
                } else {
                    f.insts.set(i, .{ .op = .copy, .ty = x.ty, .lhs = slot.value_ptr.value });
                }
                changed = true;
            } else {
                slot.value_ptr.* = .{ .value = @intCast(i), .block = b };
                if (version == m.met(b)) try forwardJoin(gpa, f, &m, &plan, b, @intCast(i));
            }
        }
    }
    if (plan.edits.items.len != 0) {
        _ = try plan.commit(gpa, f);
        return true;
    }
    return changed;
}

fn constants(a: A, f: *F, module: *const ssa.Module, scratch: A) !bool {
    var plan: Plan = .{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();
    for (f.insts.items(.op), 0..) |op, i| {
        const width: u32 = switch (op) {
            .load8 => 1,
            .load16 => 2,
            .load32 => 4,
            .load64 => 8,
            .load128 => 16,
            else => continue,
        };
        const x = f.insts.get(i);
        const from: Place = .of(f, x.lhs, true);
        if (!from.known) continue;
        const data = module.constant(f.insts.get(from.from));
        const offset = from.at +% x.rhs;
        if (offset > data.bytes.len or width > data.bytes.len - offset) continue;
        const at = data.at + @as(u32, @intCast(offset));
        const address = for (data.pointers) |p| {
            if (p.at + module.word > at and p.at < at + width) break p;
        } else {
            if (op == .load128) {
                if (x.ty != ssa.VectorOp.vsplat64.valueType()) continue;
                const slice = data.bytes[@intCast(offset)..][0..16];
                const lo = mem.readInt(u64, slice[0..8], .little);
                const hi = mem.readInt(u64, slice[8..16], .little);
                if (lo != hi or ssa.VectorOp.vsplat64.repeated(lo) == null) continue;
                const word = try plan.emit(ssa.Inst.makeConst(.u64, lo));
                _ = try plan.emit(.{
                    .op = .v128,
                    .ty = ssa.VectorOp.vsplat64.valueType(),
                    .lhs = word,
                    .rhs = word,
                    .aux = ssa.VectorOp.vsplat64.encode(),
                });
                try plan.stage(@intCast(i), .replace);
                continue;
            }
            _ = try plan.emit(ssa.Inst.makeConst(
                x.ty,
                mem.readVarInt(u64, data.bytes[@intCast(offset)..][0..width], .little),
            ));
            try plan.stage(@intCast(i), .replace);
            continue;
        };
        if (op == .load128) continue;
        if (address.at != at or width != module.word or x.ty != .u64 and x.ty != .ptr) continue;
        const target = try plan.emit(place(address) orelse continue);
        if (x.ty != .ptr) _ = try plan.emit(.{ .op = .reinterpret, .ty = x.ty, .lhs = target });
        try plan.stage(@intCast(i), .replace);
    }
    if (plan.edits.items.len == 0) return false;
    _ = try plan.commit(a, f);
    return true;
}

/// The code for an address that the loader puts into data. The functions of a vtable are kept by whoever names it.
fn place(p: ssa.DataPointer) ?ssa.Inst {
    if (p.tables.len != 0) return null;
    // Behind the end of its object, or nobody said. As an instruction it would name what comes next: `reach.zig` could
    // then drop the object, and `settled.zig` miss a write to it.
    switch (p.target) {
        .rodata, .global => |at| if (p.len == 0 and p.object != at) return null,
        .function, .external => {},
    }
    return switch (p.target) {
        .rodata => |at| .{ .op = .str_ptr, .ty = .ptr, .lhs = at, .rhs = p.len },
        .global => |at| .{ .op = .global_addr, .ty = .ptr, .lhs = at },
        .function => |id| .{ .op = .fn_ptr, .ty = .ptr, .aux = id },
        .external => null,
    };
}

test "a load of a constant is the constant, but not where the linker writes" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    const at = try m.addVtable(a, "headword", &.{0});
    const text = try m.addRodata(a, ":;");
    const slot = try m.addGlobal(a, &@as([24]u8, @splat(3)), 8);
    try m.fix(a, slot, 16);
    try m.addDataPointer(a, .{ .at = slot + 8, .target = .{ .rodata = text }, .len = 2 });
    var b = try ssa.SsaBuilder.init(a, "constant", &.{}, .u64);
    b.switchToBlock(try b.createBlock());
    const table = try b.strPtr(at, 12);
    var sum = try b.add(try b.load64(table, 0), try b.load32(table, 8));
    // The third byte, by its address and by its number.
    sum = try b.add(sum, try b.load8(try b.add(try b.reinterpret(table, .u64), try b.constU64(2)), 0));
    sum = try b.add(sum, try b.load8(try b.gep(table, try b.constU64(1), 2), 0));
    // A pointer to ";" in a place that is fixed, and a word beside it that is not.
    const global = try b.globalAddr(slot);
    sum = try b.add(sum, try b.load8(try b.load64(global, 8), 1));
    sum = try b.add(sum, try b.load64(global, 16));
    try b.ret(try b.add(sum, try b.load8(try b.strPtr(text, 2), 1)));
    var f = try b.finish();
    try t.expect(try run(a, &f, &.{}, &m, a));
    // The byte behind the pointer takes a second look.
    try t.expect(try run(a, &f, &.{}, &m, a));
    try ssa.validateFunc(a, &f, null);
    var seen: usize = 0;
    for (0..f.insts.len) |i| {
        const x = f.insts.get(i);
        try t.expect(x.op != .load8 and (x.op != .load64 or x.rhs == 16));
        if (x.op == .load32) seen += 1;
        if (x.op == .const_u64) switch (x.constVal()) {
            1, 2, 'a', ';', mem.readInt(u64, "headword", .little) => {},
            else => return error.WrongConstant,
        };
    }
    try t.expectEqual(@as(usize, 1), seen);
}

test "a load128 of repeated constant bytes folds to vsplat64 while tables and pointer ranges stay loads" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    const zeros = try m.addRodata(a, &@as([16]u8, @splat(0)));
    const ones = try m.addRodata(a, &@as([16]u8, @splat(0xff)));
    const table = try m.addRodata(a, &[_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 });
    const with_ptr = try m.addGlobal(a, &@as([16]u8, @splat(0)), 8);
    try m.fix(a, with_ptr, 16);
    try m.addDataPointer(a, .{ .at = with_ptr, .target = .{ .rodata = zeros }, .len = 16 });

    var b = try ssa.SsaBuilder.init(a, "const_load128", &.{ .ptr, .ptr }, .u64);
    b.switchToBlock(try b.createBlock());
    const v0 = try b.load128(.u8x16, try b.strPtr(zeros, 16), 0);
    const v1 = try b.load128(.u8x16, try b.strPtr(ones, 16), 0);
    const vt = try b.load128(.u8x16, try b.strPtr(table, 16), 0);
    const vp = try b.load128(.u8x16, try b.globalAddr(with_ptr), 0);
    try b.store128(try b.param(0), try b.v128(.vxor128, v0, v1), 0);
    try b.store128(try b.param(1), try b.v128(.vxor128, vt, vp), 0);
    try b.ret(try b.v128(.vword0, v1, NONE));
    var f = try b.finish();

    try t.expect(try run(a, &f, &.{}, &m, a));
    try ssa.validateFunc(a, &f, null);
    var loads_left: usize = 0;
    var splats: usize = 0;
    for (0..f.insts.len) |i| {
        const x = f.insts.get(i);
        if (x.op == .load128) loads_left += 1;
        if (x.op == .v128 and x.aux == ssa.VectorOp.vsplat64.encode()) splats += 1;
    }
    try t.expectEqual(@as(usize, 2), loads_left);
    try t.expectEqual(@as(usize, 2), splats);

    // Non-u8x16 vector loads (e.g. f32x4) preserve their exact type and stay load128.
    var fb = try ssa.SsaBuilder.init(a, "const_load128_f32x4", &.{.ptr}, .void);
    fb.switchToBlock(try fb.createBlock());
    const vf = try fb.load128(.f32x4, try fb.strPtr(zeros, 16), 0);
    try fb.store128(try fb.param(0), vf, 0);
    try fb.ret(NONE);
    var ff = try fb.finish();
    try t.expect(!try run(a, &ff, &.{}, &m, a));
    try ssa.validateFunc(a, &ff, null);
    var f32x4_loads: usize = 0;
    for (ff.insts.items(.op), ff.insts.items(.ty)) |op, ty| {
        if (op == .load128 and ty == .f32x4) f32x4_loads += 1;
    }
    try t.expectEqual(@as(usize, 1), f32x4_loads);
}

test "a load indexed by a phi reads the low bytes of the last store on every incoming edge" {
    const t = std.testing;
    const Case = enum {
        byte,
        constant,
        half,
        int,
        word,
        both,
        other_index,
        other_offset,
        scaled,
        ancestor,
        clobber,
        join_write,
        fence,
        short,
    };
    for (enums.values(Case)) |case| {
        errdefer debug.print("case {t}\n", .{case});
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "edge", &.{ .u64, .u64, .u64, .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const base = try b.stackAlloc(32, 8);
        const first = if (case == .constant) try b.constU64(1) else try b.param(1);
        const second = if (case == .constant) try b.constU64(9) else try b.param(2);
        const x = try b.param(3);
        const y = try b.param(4);
        const p = try b.gep(base, first, 1);
        const q = try b.gep(base, second, 1);
        if (case == .ancestor) try b.store16(q, y, 1);
        try b.branch(try b.param(0), left, right);
        b.switchToBlock(left);
        try b.writeVar(0, left, first);
        switch (case) {
            .half => try b.store16(p, x, 1),
            .int => try b.store32(p, x, 1),
            .word, .both => try b.store64(p, x, 1),
            else => try b.store8(p, x, 1),
        }
        try b.jump(join);
        b.switchToBlock(right);
        try b.writeVar(0, right, second);
        switch (case) {
            .half, .int, .word, .both => try b.store64(q, y, 1),
            .other_index => try b.store16(p, y, 1),
            .other_offset => try b.store16(q, y, 0),
            .ancestor => {},
            else => try b.store16(q, y, 1),
        }
        if (case == .clobber) try b.store8(p, x, 1);
        if (case == .fence) try b.compilerFence();
        try b.jump(join);
        b.switchToBlock(join);
        const index = try b.readVar(0, join);
        const address = if (case == .scaled) try b.gep(base, index, 2) else try b.add(base, index);
        if (case == .join_write) try b.store8(q, x, 1);
        try b.ret(switch (case) {
            .word => try b.load64(address, 1),
            .both => try b.add(try b.load8(address, 1), try b.load64(address, 1)),
            .int => try b.load32(address, 1),
            .half, .short => try b.load16(address, 1),
            else => try b.load8(address, 1),
        });
        var f = try b.finish();
        // Incoming values are keyed by block, not by predecessor order.
        mem.reverse(ssa.PhiIncoming, f.phi_incomings.items);
        const mask: u64 = switch (case) {
            .byte, .constant => 0xff,
            .half => 0xffff,
            .int => 0xffffffff,
            .word, .both => math.maxInt(u64),
            else => 0,
        };
        const m: ssa.Module = .{};
        for ([_]bool{ false, true }) |after| {
            if (after) try t.expectEqual(mask != 0, try run(a, &f, &.{}, null, a));
            try ssa.validateFunc(a, &f, null);
            if (mask == 0) continue;
            if (after) for (f.insts.items(.op)) |op| try t.expect(!op.isLoad());
            if (after and case == .both) try t.expectEqual(3, mem.countScalar(ssa.Op, f.insts.items(.op), .phi));
            for (0..2) |edge| {
                const words = [_]u64{ edge, 1, 9, 0xff00aa55_123456ab, 0xdeadbeef_4567dd82 };
                var args: [words.len]ssa.Interp.Value = undefined;
                for (&args, words) |*arg, word| arg.* = .{ .word = word };
                var interp = ssa.Interp.init(a, &m, .{});
                const stored = if (edge == 1) words[3] else words[4];
                const expected = if (case == .both) stored +% (stored & 255) else stored & mask;
                try t.expectEqual(expected, try (try interp.run(&f, &args)).bits());
            }
        }
    }
}

test "a load is reused below it, and not where one way in writes" {
    const t = std.testing;
    for ([_]enum { nothing, beside, there }{ .nothing, .beside, .there }) |way| {
        const written = way == .there;
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "again", &.{ .ptr, .u64 }, .u64);
        const entry = try b.createBlock();
        const one = try b.createBlock();
        const both = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        const first = try b.load64(p, 8);
        try b.branch(n, one, both);
        b.switchToBlock(one);
        // The load reads the bytes from 8 to 16.
        switch (way) {
            .nothing => {},
            .beside => try b.store8(p, n, 7),
            .there => try b.store8(p, n, 15),
        }
        try b.jump(both);
        b.switchToBlock(both);
        try b.ret(try b.add(first, try b.load64(p, 8)));
        var f = try b.finish();
        try t.expectEqual(!written, try run(a, &f, &.{}, null, a));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@as(usize, if (written) 2 else 1), mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
    }
}

test "a load is reused under another name of its address, and not at another address" {
    const t = std.testing;
    // `while i < v.len() { v[i] }`: each use of the vector borrows it anew, and each borrow names a field anew.
    for ([_]enum { borrowed, field, element, beside, unknown }{
        .borrowed,
        .field,
        .element,
        .beside,
        .unknown,
    }, [_]usize{ 1, 1, 1, 2, 2 }) |kind, left| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "names", &.{ .u64, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const first = try b.load64(try b.know(p, .{ .nonzero = true }), 16);
        const other = try b.know(p, .{ .nonzero = true });
        const again = switch (kind) {
            .borrowed => try b.load64(other, 16),
            .field => try b.load64(try b.reinterpret(try b.add(other, try b.constU64(16)), .ptr), 0),
            .element => try b.load64(try b.gep(try b.reinterpret(other, .ptr), try b.constU64(1), 8), 8),
            .beside => try b.load64(try b.add(other, try b.constU64(16)), 8),
            .unknown => try b.load64(try b.add(other, try b.param(1)), 16),
        };
        try b.ret(try b.sub(first, again));
        var f = try b.finish();
        try t.expectEqual(left == 1, try run(a, &f, &.{}, null, a));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(left, mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
    }
}

test "a load of an element is reused under another name of the slice or the index, and not at another index or after a write" {
    const t = std.testing;
    const Case = enum { same, swapped, scaled, moved, next, wider, stored };
    for (enums.values(Case)) |case| {
        for ([_]bool{ false, true }) |turns| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var b = try ssa.SsaBuilder.init(a, "element", &.{ .u64, .u64 }, .u64);
            const entry = try b.createBlock();
            const top = try b.createBlock();
            const below = try b.createBlock();
            const out = try b.createBlock();
            b.switchToBlock(entry);
            const p = try b.param(0);
            try b.writeVar(0, entry, try b.param(1));
            try b.jump(top);
            b.switchToBlock(top);
            const i = try b.readVar(0, top);
            const one = try b.constU64(1);
            const first = try b.load64(try b.add(try b.know(p, .{ .nonzero = true }), i), 8);
            // In a loop the index is another one each turn, and so is the word.
            try b.writeVar(0, top, try b.add(i, one));
            try b.branch(first, below, out);
            b.switchToBlock(below);
            const name = try b.know(p, .{ .nonzero = true });
            const again = switch (case) {
                .same => try b.load64(try b.know(try b.add(name, i), .{ .nonzero = true }), 8),
                .swapped => try b.load64(try b.add(try b.add(i, one), name), 7),
                .scaled => try b.load64(try b.reinterpret(try b.gep(try b.reinterpret(name, .ptr), i, 1), .u64), 8),
                .moved => try b.load64(try b.add(try b.add(name, one), i), 7),
                .next => try b.load64(try b.add(name, try b.add(i, one)), 8),
                .wider => try b.load64(try b.gep(try b.reinterpret(name, .ptr), i, 8), 8),
                .stored => word: {
                    try b.store64(try b.add(name, first), i, 0);
                    break :word try b.load64(try b.add(name, i), 8);
                },
            };
            if (turns) try b.branch(again, top, out) else try b.jump(out);
            b.switchToBlock(out);
            try b.ret(first);
            for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
            var f = try b.finish();
            const once = switch (case) {
                .same, .swapped, .scaled, .moved => true,
                .next, .wider, .stored => false,
            };
            try t.expectEqual(once, try run(a, &f, &.{}, null, a));
            try ssa.validateFunc(a, &f, null);
            try t.expectEqual(@as(usize, if (once) 1 else 2), mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
        }
    }
}

test "what a shared argument covers is the same after a write elsewhere" {
    const t = std.testing;
    for ([_]enum { shared, exclusive, past, slice, inlined }{
        .shared,
        .exclusive,
        .past,
        .slice,
        .inlined,
    }, [_]usize{ 1, 2, 2, 2, 2 }) |kind, left| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "shared", &.{ .u64, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const out = try b.param(1);
        const name = if (kind == .inlined) try b.know(p, .{}) else p;
        const first = try b.load64(name, 16);
        try b.store64(out, first, 0);
        try b.ret(try b.mul(first, try b.load64(name, 16)));
        var f = try b.finish();
        const at = mem.findScalar(ssa.Op, f.insts.items(.op), if (kind == .inlined) .copy else .param).?;
        f.insts.items(.rhs)[at] = @bitCast(ssa.Borrow{
            .input = 0,
            .frozen = kind != .exclusive,
            .exclusive = kind == .exclusive,
            .alignment = 8,
            .bytes = if (kind == .past) 23 else 24,
            .counted = kind == .slice,
        });
        if (kind == .inlined) f.insts.items(.aux)[at] = 1;
        try t.expectEqual(left == 1, try run(a, &f, &.{}, null, a));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(left, mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
    }
}

test "what orders memory ends what is known of it, and is never reused itself" {
    const t = std.testing;
    for (0..3) |kind| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "ordered", &.{ .ptr, .ptr }, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const flag = try b.param(1);
        const first = try b.load64(p, 0);
        // The writer sets the flag after the word. Volatile accesses are ordered ones as well.
        const seen = if (kind == 0) try b.atomicLoad(.u64, flag) else first;
        if (kind == 1) try b.atomicFence();
        const again = if (kind == 2) try b.add(try b.atomicLoad(.u64, p), try b.atomicLoad(.u64, p)) else seen;
        try b.ret(try b.add(try b.add(first, again), try b.load64(p, 0)));
        var f = try b.finish();
        try t.expect(!try run(a, &f, &.{}, null, a));
        try t.expectEqual(2, mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
        try t.expectEqual(@as(usize, switch (kind) {
            0 => 1,
            1 => 0,
            else => 2,
        }), mem.countScalar(ssa.Op, f.insts.items(.op), .atomic_load));
    }
}

test "a write elsewhere does not end what is known of a load, and one to the same bytes does" {
    const t = std.testing;
    const Case = enum {
        field,
        overlap,
        unique,
        shared,
        promised,
        behind,
        slice,
        call_elsewhere,
        call_here,
        call_anywhere,
        apart,
        taken,
        found,
        found_taken,
        lent,
        lent_written,
        marked,
    };
    for (enums.values(Case)) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "elsewhere", &.{ .ptr, .ptr, .u64 }, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const q = try b.param(1);
        const n = try b.param(2);
        // What is promised ends where the value ends, and of a slice it is not known where that is.
        if (case == .promised or case == .behind or case == .slice)
            b.insts.items(.rhs)[p] = @bitCast(ssa.Borrow{
                .input = 0,
                .frozen = true,
                .alignment = 8,
                .bytes = if (case == .behind) 15 else 16,
                .counted = case == .slice,
            });
        // The same place under two names.
        const field = try b.add(p, try b.constU64(8));
        const first = try b.load64(p, 8);
        if (case == .taken) _ = try b.call(1, .void, &.{ q, p });
        if (case == .found_taken) try b.store64(q, p, 0);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
        b.switchToBlock(body);
        switch (case) {
            .field => try b.store64(field, i, 8),
            .overlap => try b.store32(field, i, 4),
            .unique, .shared, .promised, .behind, .slice => try b.store64(q, i, 8),
            .call_elsewhere, .call_here => _ = try b.call(0, .void, &.{ p, i }),
            .call_anywhere, .apart, .taken => _ = try b.call(1, .void, &.{ q, i }),
            // An address that was in memory is that of something else, unless this one was put there.
            .found, .found_taken, .marked => try b.store64(try b.load64(q, 0), i, 8),
            .lent, .lent_written => _ = try b.call(if (case == .lent) 2 else 3, .void, &.{ i, p }),
        }
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(done);
        // As an inlined callee has it, in the block of its body.
        const again = if (case == .marked) try b.know(field, .{}) else field;
        if (case == .marked) {
            b.insts.items(.rhs)[again] = @bitCast(ssa.Borrow{ .input = 0, .alignment = 8, .bytes = 8 });
            b.insts.items(.aux)[again] = 1;
        }
        try b.ret(try b.add(first, try b.load64(again, 0)));
        var f = try b.finish();
        switch (case) {
            .unique, .apart, .taken, .found, .found_taken, .lent, .lent_written, .marked => f.param_noalias_mask = 1,
            else => {},
        }
        const at: u8 = if (case == .call_here) 12 else 16;
        const callees = [_]ssa.Attributes{
            .{ .writes_only_arg0 = true, .written_first = at, .written_end = at + 4 },
            .{},
            .{ .lent = 2, .unwritten = 2 },
            .{ .lent = 2 },
        };
        const kept = switch (case) {
            .field, .unique, .promised, .call_elsewhere, .apart, .found, .lent, .marked => true,
            .overlap,
            .shared,
            .behind,
            .slice,
            .call_here,
            .call_anywhere,
            .taken,
            .found_taken,
            .lent_written,
            => false,
        };
        errdefer debug.print("{s}\n", .{@tagName(case)});
        try t.expectEqual(kept, try run(a, &f, &callees, null, a));
        try ssa.validateFunc(a, &f, null);
        const pointers: usize = @intFromBool(case == .found or case == .found_taken or case == .marked);
        try t.expectEqual(
            pointers + @as(usize, if (kept) 1 else 2),
            mem.countScalar(ssa.Op, f.insts.items(.op), .load64),
        );
    }
}

test "an address made in a loop is another one in each turn" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // for i in 0..n { sum += p[i]; p[i + 1] = sum; } The store is beside the load of its turn, and is the next one's.
    var b = try ssa.SsaBuilder.init(a, "running", &.{ .ptr, .u64 }, .u64);
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    const n = try b.param(1);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const at = try b.gep(p, i, 8);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
    b.switchToBlock(body);
    const seen = try b.load64(at, 0);
    try b.store64(at, try b.add(seen, seen), 8);
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    b.switchToBlock(done);
    try b.ret(try b.load64(at, 0));
    var f = try b.finish();
    try t.expect(!try run(a, &f, &.{}, null, a));
}

test "loads separates globals, indexed fields, private stack/heap, and forwards narrow/f64 stores" {
    const t = std.testing;
    const Case = enum {
        global_disjoint,
        global_overlap,
        indexed_disjoint,
        indexed_overlap,
        private_stack_derived,
        escaped_stack_derived,
        fresh_heap_disjoint,
        narrow_const_cross_block,
        narrow_masked_forward,
        f64_forward,
    };
    for (enums.values(Case)) |case| {
        errdefer debug.print("case {t}\n", .{case});
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        try m.globals.appendNTimes(a, 0, ssa.Module.runtime_globals_size);
        const g0 = try m.addGlobal(a, &.{ 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 }, 8);
        const malloc_sym = try m.internExternSym(a, "malloc");
        var b = try ssa.SsaBuilder.init(
            a,
            "loads_ext",
            &.{ .ptr, .ptr, .u64 },
            if (case == .f64_forward) .f64 else .u64,
        );
        const entry = try b.createBlock();
        const next = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const q = try b.param(1);
        const idx = try b.param(2);
        const eight = try b.constU64(8);
        const four = try b.constU64(4);
        switch (case) {
            .global_disjoint, .global_overlap => {
                const a0 = try b.globalAddr(g0);
                const a8 = try b.globalAddr(g0 + 8);
                const first = try b.load64(a0, if (case == .global_disjoint) 0 else 4);
                try b.store32(a8, idx, 0);
                try b.jump(next);
                b.switchToBlock(next);
                const again = try b.load64(
                    try b.globalAddr(g0),
                    if (case == .global_disjoint) 0 else 4,
                );
                try b.ret(try b.add(first, again));
            },
            .indexed_disjoint, .indexed_overlap => {
                const elem = try b.gep(p, idx, 16);
                const first = try b.load64(elem, 0);
                const other = try b.add(elem, if (case == .indexed_disjoint) eight else four);
                try b.store32(other, idx, 0);
                try b.jump(next);
                b.switchToBlock(next);
                try b.ret(try b.add(first, try b.load64(elem, 0)));
            },
            .private_stack_derived, .escaped_stack_derived => {
                const slot = try b.stackAlloc(16, 8);
                try b.store64(slot, idx, 8);
                if (case == .escaped_stack_derived) try b.store64(q, slot, 0);
                const field = try b.add(slot, eight);
                const first = try b.load64(field, 0);
                try b.store64(try b.load64(q, 0), idx, 0);
                try b.jump(next);
                b.switchToBlock(next);
                try b.ret(try b.add(first, try b.load64(field, 0)));
            },
            .fresh_heap_disjoint => {
                const alloc = try b.externAddr(malloc_sym);
                const h = try b.callIndirect(alloc, .ptr, &.{try b.constU64(64)});
                try b.store64(h, idx, 0);
                try b.store64(p, idx, 0);
                try b.jump(next);
                b.switchToBlock(next);
                try b.ret(try b.load64(h, 0));
            },
            .narrow_const_cross_block => {
                try b.store32(p, try b.constU64(0x1_deadbeef), 0);
                try b.store32(p, idx, 4);
                try b.jump(next);
                b.switchToBlock(next);
                try b.ret(try b.load32(p, 0));
            },
            .narrow_masked_forward => {
                const masked = try b.bitAnd(idx, try b.constU64(0xffff));
                try b.store16(p, masked, 0);
                try b.store16(p, idx, 2);
                try b.jump(next);
                b.switchToBlock(next);
                try b.ret(try b.load16(p, 0));
            },
            .f64_forward => {
                const fv = try b.convertFloat(idx, .f64, false);
                try b.store64(p, fv, 0);
                try b.store64(p, idx, 8);
                try b.jump(next);
                b.switchToBlock(next);
                try b.ret(try b.load64(p, 0));
                b.insts.items(.ty)[b.insts.len - 2] = .f64;
            },
        }
        var f = try b.finish();
        if (case == .fresh_heap_disjoint) {
            for (0..f.insts.len) |k| {
                var x = f.insts.get(k);
                @import("cfg.zig").heapOrigin(&m, .allocate, (&x)[0..1]);
                f.insts.set(k, x);
            }
        }
        const should_opt = switch (case) {
            .global_disjoint,
            .indexed_disjoint,
            .private_stack_derived,
            .fresh_heap_disjoint,
            .narrow_const_cross_block,
            .narrow_masked_forward,
            .f64_forward,
            => true,
            .global_overlap, .indexed_overlap, .escaped_stack_derived => false,
        };
        var orig = try f.clone(a);
        const changed = try run(a, &f, &.{}, null, a);
        try ssa.validateFunc(a, &f, null);
        // For escaped_stack_derived, `first` validly forwards from the preceding store to `slot`,
        // while the second load in `next` must NOT cross `store64(load64(q, 0), ...)`.
        if (case == .private_stack_derived or case == .escaped_stack_derived) {
            const nxt = f.blocks.items[next];
            const rem = mem.countScalar(ssa.Op, f.insts.items(.op)[nxt.inst_start..nxt.inst_end], .load64);
            try t.expectEqual(@as(usize, if (should_opt) 0 else 1), rem);
        } else {
            try t.expectEqual(should_opt, changed);
        }
        // Differential interpreter check for cases without external malloc call.
        if (case != .fresh_heap_disjoint) {
            var interp0 = ssa.Interp.init(a, &m, .{});
            var interp1 = ssa.Interp.init(a, &m, .{});
            try interp0.give();
            try interp1.give();
            const buf0 = try interp0.allocate(64, 8);
            const buf1 = try interp1.allocate(64, 8);
            for (0..8) |k| {
                try interp0.store(.{ .slot = buf0 }, @intCast(k * 8), 8, .{ .word = 0x100 + k * 13 });
                try interp1.store(.{ .slot = buf1 }, @intCast(k * 8), 8, .{ .word = 0x100 + k * 13 });
            }
            const ptr0 = try interp0.allocate(16, 8);
            const ptr1 = try interp1.allocate(16, 8);
            try interp0.store(.{ .slot = ptr0 }, 0, 8, .{ .slot = buf0 });
            try interp1.store(.{ .slot = ptr1 }, 0, 8, .{ .slot = buf1 });
            const arg2: u64 = if (case == .indexed_disjoint or case == .indexed_overlap) 1 else 0x123456;
            const r0 = try (try interp0.run(
                &orig,
                &.{ .{ .slot = buf0 }, .{ .slot = ptr0 }, .{ .word = arg2 } },
            )).bits();
            const r1 = try (try interp1.run(
                &f,
                &.{ .{ .slot = buf1 }, .{ .slot = ptr1 }, .{ .word = arg2 } },
            )).bits();
            try t.expectEqual(r0, r1);
            if (case == .narrow_const_cross_block) try t.expectEqual(@as(u64, 0xdeadbeef), r1);
        }
    }
}

test "loads rejects oversized lsr shifts, pointer-typed zero additions, and f32 reinterpretations" {
    const t = std.testing;
    // 1. Oversized lsr shift counts wrap modulo 64 across all narrow widths (1, 2, 4).
    for ([_]u32{ 1, 2, 4 }) |width| {
        const min_shift: u64 = 64 - width * 8;
        for ([_]u64{ 63, 64, 65, 127, 128 }) |shift| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var b = try ssa.SsaBuilder.init(a, "lsr_wrap", &.{ .ptr, .u64 }, .u64);
            b.switchToBlock(try b.createBlock());
            const p = try b.param(0);
            const x = try b.param(1);
            const shifted = try b.lsr(x, try b.constU64(shift));
            switch (width) {
                1 => {
                    try b.store8(p, shifted, 0);
                    try b.ret(try b.load8(p, 0));
                },
                2 => {
                    try b.store16(p, shifted, 0);
                    try b.ret(try b.load16(p, 0));
                },
                else => {
                    try b.store32(p, shifted, 0);
                    try b.ret(try b.load32(p, 0));
                },
            }
            var f = try b.finish();
            const eff = shift & 63;
            try t.expectEqual(eff >= min_shift, try run(a, &f, &.{}, null, a));
            try ssa.validateFunc(a, &f, null);
        }
    }

    // 2. Pointer-typed zero added to a derived stack address (directly or via shl 0) must NOT separate from the slot.
    for ([_]bool{ false, true }) |via_shl| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "ptr_zero_add", &.{.ptr}, .u64);
        b.switchToBlock(try b.createBlock());
        const z = try b.param(0);
        const s = try b.stackAlloc(16, 8);
        const derived = try b.add(s, try b.constU64(8));
        const rhs = if (via_shl) try b.shl(derived, try b.constU64(0)) else derived;
        const q = try b.add(z, rhs);
        try b.store64(s, try b.constU64(11), 8);
        try b.store64(q, try b.constU64(22), 0);
        try b.ret(try b.load64(s, 8));
        var f = try b.finish();
        try t.expect(!try run(a, &f, &.{}, null, a));
        try ssa.validateFunc(a, &f, null);
    }

    // 3. Reinterpreting a pointer through f32 truncates upper bits and must NOT equate addresses.
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "f32_reint", &.{.ptr}, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const as_f32 = try b.reinterpret(p, .f32);
        const q = try b.reinterpret(as_f32, .u64);
        try b.store64(p, try b.constU64(11), 0);
        try b.ret(try b.load64(q, 0));
        var f = try b.finish();
        try t.expect(!try run(a, &f, &.{}, null, a));
        try ssa.validateFunc(a, &f, null);
    }

    // 4. Nullable `malloc` result combined dynamically (`add`, `gep`, or unknown-range `writes_only_arg0` call)
    //    with a `.u64` param must NOT claim heap provenance (`0 + p == p`).
    for ([_]enum { add_dyn, gep_dyn, call_unknown_range }{ .add_dyn, .gep_dyn, .call_unknown_range }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        const malloc_sym = try m.internExternSym(a, "malloc");
        var b = try ssa.SsaBuilder.init(a, "nullable_heap_dyn", &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const h = try b.callIndirect(try b.externAddr(malloc_sym), .ptr, &.{try b.constU64(64)});
        const first = try b.load64(p, 0);
        switch (case) {
            .add_dyn => try b.store64(try b.add(h, p), try b.constU64(99), 0),
            .gep_dyn => try b.store64(try b.gep(h, p, 1), try b.constU64(99), 0),
            .call_unknown_range => _ = try b.call(0, .void, &.{ h, p }),
        }
        try b.ret(try b.add(first, try b.load64(p, 0)));
        var f = try b.finish();
        for (0..f.insts.len) |k| {
            var x = f.insts.get(k);
            @import("cfg.zig").heapOrigin(&m, .allocate, (&x)[0..1]);
            f.insts.set(k, x);
        }
        const facts = [_]ssa.Attributes{.{ .writes_only_arg0 = true, .lent = 1 }};
        try t.expect(!try run(a, &f, if (case == .call_unknown_range) &facts else &.{}, null, a));
        try ssa.validateFunc(a, &f, null);
    }
}

test "loads folds load(select(c, p, q)) when both arms dominate without aliasing stores" {
    const t = std.testing;
    const Case = enum { same_block, dom_block, non_aliasing_store, aliasing_store, one_arm_only };
    for (enums.values(Case)) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "load_select", &.{ .ptr, .ptr, .ptr, .u64 }, .u64);
        const entry = try b.createBlock();
        const body = if (case == .dom_block) try b.createBlock() else entry;
        b.switchToBlock(entry);
        const p = try b.param(0);
        const q = try b.param(1);
        const r = try b.param(2);
        const flag = try b.param(3);
        const lp = try b.load64(p, 0);
        const lq = if (case != .one_arm_only) try b.load64(q, 0) else NONE;
        if (case == .dom_block) {
            try b.jump(body);
            b.switchToBlock(body);
        }
        if (case == .non_aliasing_store) {
            const local = try b.stackAlloc(8, 8);
            try b.store64(local, flag, 0);
        } else if (case == .aliasing_store) {
            try b.store64(r, flag, 0);
        }
        const cond = try b.cmp(.cmp_ne, flag, try b.constU64(0));
        const ptr = try b.select(.ptr, cond, p, q);
        const loaded = try b.load64(ptr, 0);
        const keep = if (lq != NONE) try b.add(lp, lq) else lp;
        try b.ret(try b.add(loaded, keep));
        var orig = try b.finish();
        var f = try orig.clone(a);
        const should_fold = case == .same_block or case == .dom_block or case == .non_aliasing_store;
        try t.expectEqual(should_fold, try run(a, &f, &.{}, null, a));
        try ssa.validateFunc(a, &f, null);
        const loads_left = mem.countScalar(ssa.Op, f.insts.items(.op), .load64);
        try t.expectEqual(@as(usize, if (should_fold) 2 else if (case == .one_arm_only) 2 else 3), loads_left);

        // Interpreter check on both branches of `flag`, including aliasing `r == q`.
        var m0: ssa.Module = .{};
        var m1: ssa.Module = .{};
        _ = try m0.addFunction(a, orig);
        _ = try m1.addFunction(a, f);
        for ([_]u64{ 0, 1 }) |fl| {
            var vm0 = ssa.Interp.init(a, &m0, .{});
            var vm1 = ssa.Interp.init(a, &m1, .{});
            const sp0 = try vm0.allocate(8, 8);
            const sq0 = try vm0.allocate(8, 8);
            const sp1 = try vm1.allocate(8, 8);
            const sq1 = try vm1.allocate(8, 8);
            try vm0.store(.{ .slot = sp0 }, 0, 8, .{ .word = 100 });
            try vm0.store(.{ .slot = sq0 }, 0, 8, .{ .word = 200 });
            try vm1.store(.{ .slot = sp1 }, 0, 8, .{ .word = 100 });
            try vm1.store(.{ .slot = sq1 }, 0, 8, .{ .word = 200 });
            const r0 = try (try vm0.run(
                &m0.functions.items[0],
                &.{ .{ .slot = sp0 }, .{ .slot = sq0 }, .{ .slot = sq0 }, .{ .word = fl } },
            )).bits();
            const r1 = try (try vm1.run(
                &m1.functions.items[0],
                &.{ .{ .slot = sp1 }, .{ .slot = sq1 }, .{ .slot = sq1 }, .{ .word = fl } },
            )).bits();
            try t.expectEqual(r0, r1);
        }
    }

    // Negative displacement cancellation (`load64(select(c, p, q) + (-8), 8)`) folds, while a narrowing
    // `select.u16(c, p, q)` must NOT forward to full-width `p`/`q` loads.
    for ([_]bool{ false, true }) |narrow_select| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "load_select_edge", &.{ .ptr, .ptr, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const q = try b.param(1);
        const flag = try b.param(2);
        const lp = try b.load64(p, 0);
        const lq = try b.load64(q, 0);
        const cond = try b.cmp(.cmp_ne, flag, try b.constU64(0));
        const loaded = if (narrow_select) blk: {
            const narrow = try b.select(.u16, cond, p, q);
            break :blk try b.load64(narrow, 0);
        } else blk: {
            const sel = try b.select(.ptr, cond, p, q);
            const shifted = try b.add(sel, try b.constU64(@bitCast(@as(i64, -8))));
            break :blk try b.load64(shifted, 8);
        };
        try b.ret(try b.add(loaded, try b.add(lp, lq)));
        var f = try b.finish();
        try t.expectEqual(!narrow_select, try run(a, &f, &.{}, null, a));
        try ssa.validateFunc(a, &f, null);
    }
}

test "loads preserves disjoint loads across C-library call_indirect and invalidates aliasing writes" {
    const t = std.testing;
    const Case = enum {
        excl_param_across_memcpy,
        excl_param_across_memmove,
        excl_param_across_memset,
        slot_across_memcpy_src,
        slot_disjoint_const_range,
        excl_across_memcmp,
        excl_across_bcmp,
        excl_across_strlen,
        excl_across_zero_memcpy,
        raw_across_private_slot_memcpy,
        shared_across_memcmp_not_extended,
        indexed_across_memcmp_not_extended,
        clobber_slot_same_range,
        clobber_slot_dyn_len,
        clobber_raw_aliasing_memcpy,
        clobber_ret_used_escape,
        clobber_unknown_indirect,
    };
    for (enums.values(Case)) |case| {
        errdefer debug.print("case {t}\n", .{case});
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        const sym_name: []const u8 = switch (case) {
            .excl_param_across_memmove => "memmove",
            .excl_param_across_memset => "memset",
            .excl_across_memcmp, .shared_across_memcmp_not_extended, .indexed_across_memcmp_not_extended => "memcmp",
            .excl_across_bcmp => "bcmp",
            .excl_across_strlen => "strlen",
            .clobber_unknown_indirect => "unknown_fn",
            else => "memcpy",
        };
        const sym = try m.internExternSym(a, sym_name);

        var b = try ssa.SsaBuilder.init(a, "loads_lib", &.{ .ptr, .ptr, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const q = try b.param(1);
        const n = try b.param(2);
        const slot = try b.stackAlloc(32, 8);
        const callee = try b.externAddr(sym);
        const eight = try b.constU64(8);
        const zero = try b.constU64(0);
        var extra_loads: usize = 0;

        const first_and_second: [2]Id = switch (case) {
            .excl_param_across_memcpy, .excl_param_across_memmove, .excl_param_across_memset => blk: {
                // `p` is an exclusive `&mut Vec`-like struct; `buf` is loaded from `p` (unknown base).
                const buf = try b.load64(p, 0);
                extra_loads = 1;
                const first = try b.load64(p, 16);
                const arg1 = if (case == .excl_param_across_memset) zero else q;
                _ = try b.callIndirect(callee, .void, &.{ try b.add(buf, first), arg1, n });
                break :blk .{ first, try b.load64(p, 16) };
            },
            .slot_across_memcpy_src => blk: {
                const field = try b.add(slot, eight);
                const first = try b.load64(field, 0);
                _ = try b.callIndirect(callee, .void, &.{ q, slot, n });
                break :blk .{ first, try b.load64(field, 0) };
            },
            .slot_disjoint_const_range => blk: {
                const field = try b.add(slot, try b.constU64(16));
                const first = try b.load64(field, 0);
                _ = try b.callIndirect(callee, .void, &.{ slot, q, eight });
                break :blk .{ first, try b.load64(field, 0) };
            },
            .excl_across_memcmp, .excl_across_bcmp, .shared_across_memcmp_not_extended => blk: {
                const first = try b.load64(p, 0);
                _ = try b.callIndirect(callee, .u64, &.{ p, q, n });
                break :blk .{ first, try b.load64(p, 0) };
            },
            .excl_across_strlen => blk: {
                const first = try b.load64(p, 0);
                _ = try b.callIndirect(callee, .u64, &.{p});
                break :blk .{ first, try b.load64(p, 0) };
            },
            .excl_across_zero_memcpy => blk: {
                const first = try b.load64(p, 0);
                _ = try b.callIndirect(callee, .void, &.{ q, p, zero });
                break :blk .{ first, try b.load64(p, 0) };
            },
            .raw_across_private_slot_memcpy => blk: {
                const first = try b.load64(p, 0);
                _ = try b.callIndirect(callee, .void, &.{ slot, q, eight });
                break :blk .{ first, try b.load64(p, 0) };
            },
            .indexed_across_memcmp_not_extended => blk: {
                const elem = try b.gep(p, n, 8);
                const first = try b.load64(elem, 0);
                _ = try b.callIndirect(callee, .u64, &.{ p, q, eight });
                break :blk .{ first, try b.load64(elem, 0) };
            },
            .clobber_slot_same_range => blk: {
                const field = try b.add(slot, eight);
                const first = try b.load64(field, 0);
                _ = try b.callIndirect(callee, .void, &.{ slot, q, try b.constU64(16) });
                break :blk .{ first, try b.load64(field, 0) };
            },
            .clobber_slot_dyn_len => blk: {
                const field = try b.add(slot, eight);
                const first = try b.load64(field, 0);
                _ = try b.callIndirect(callee, .void, &.{ slot, q, n });
                break :blk .{ first, try b.load64(field, 0) };
            },
            .clobber_raw_aliasing_memcpy => blk: {
                const first = try b.load64(p, 0);
                _ = try b.callIndirect(callee, .void, &.{ q, p, n });
                break :blk .{ first, try b.load64(p, 0) };
            },
            .clobber_ret_used_escape => blk: {
                const first = try b.load64(slot, 16);
                const ret_ptr = try b.callIndirect(callee, .ptr, &.{ slot, q, eight });
                try b.store64(ret_ptr, n, 16);
                break :blk .{ first, try b.load64(slot, 16) };
            },
            .clobber_unknown_indirect => blk: {
                const first = try b.load64(p, 0);
                _ = try b.callIndirect(callee, .void, &.{ q, p, n });
                break :blk .{ first, try b.load64(p, 0) };
            },
        };
        try b.ret(try b.add(first_and_second[0], first_and_second[1]));
        var f = try b.finish();
        if (case == .excl_param_across_memcpy or
            case == .excl_param_across_memmove or
            case == .excl_param_across_memset or
            case == .excl_across_memcmp or
            case == .excl_across_bcmp or
            case == .excl_across_strlen or
            case == .excl_across_zero_memcpy)
        {
            f.param_noalias_mask = 1;
        }
        const should_reuse = switch (case) {
            .excl_param_across_memcpy,
            .excl_param_across_memmove,
            .excl_param_across_memset,
            .slot_across_memcpy_src,
            .slot_disjoint_const_range,
            .excl_across_memcmp,
            .excl_across_bcmp,
            .excl_across_strlen,
            .excl_across_zero_memcpy,
            .raw_across_private_slot_memcpy,
            => true,
            .shared_across_memcmp_not_extended,
            .indexed_across_memcmp_not_extended,
            .clobber_slot_same_range,
            .clobber_slot_dyn_len,
            .clobber_raw_aliasing_memcpy,
            .clobber_ret_used_escape,
            .clobber_unknown_indirect,
            => false,
        };
        try t.expectEqual(should_reuse, try run(a, &f, &.{}, &m, a));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(
            extra_loads + @as(usize, if (should_reuse) 1 else 2),
            mem.countScalar(ssa.Op, f.insts.items(.op), .load64),
        );
    }
}
