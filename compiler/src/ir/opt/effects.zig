//! Immutable facts for one optimization batch. Incoming flags never prove effects.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Attrs = ssa.Attributes;
const derived = @import("derived.zig");
const Allocator = std.mem.Allocator;

/// An explicit stack bounds depth even for long call chains. An edge to an
/// unfinished ancestor sees no guarantees, so cycles cannot prove themselves.
pub fn infer(a: Allocator, module: *const ssa.Module) !ssa.CalleeFacts {
    const funcs = module.functions.items;
    const facts = try a.alloc(Attrs, funcs.len);
    errdefer a.free(facts);
    const seen = try a.alloc(bool, funcs.len);
    defer a.free(seen);
    @memset(seen, false);
    const Frame = struct { id: usize, next: usize = 0 };
    const stack = try a.alloc(Frame, funcs.len);
    defer a.free(stack);
    var most: usize = 0;
    for (funcs) |*f| most = @max(most, f.insts.len);
    const from = try a.alloc(derived.Mask, most);
    defer a.free(from);
    for (funcs, facts) |*f, *out| out.* = .{
        .cold = f.attrs.cold,
        .noreturn_ = f.attrs.noreturn_,
        .inlining = f.attrs.inlining,
        .made = made(f),
    };
    for (funcs, 0..) |_, root| {
        if (seen[root]) continue;
        seen[root] = true;
        stack[0] = .{ .id = root };
        var depth: usize = 1;
        while (depth != 0) {
            const frame = &stack[depth - 1];
            const f = &funcs[frame.id];
            while (std.mem.findScalarPos(ssa.Op, f.insts.items(.op), frame.next, .call)) |i| {
                frame.next = i + 1;
                const id = f.insts.items(.aux)[i];
                if (id >= funcs.len or seen[id]) continue;
                seen[id] = true;
                stack[depth] = .{ .id = id };
                depth += 1;
                break;
            } else {
                facts[frame.id] = analyze(f, module, facts, facts[frame.id]);
                borrows(f, module, facts, from[0..f.insts.len], &facts[frame.id]);
                depth -= 1;
            }
        }
    }
    return facts;
}

fn made(f: *const ssa.Function) u7 {
    if (f.param_count == 0 or f.convention != .system or f.ret_type.isPair()) return 0;
    for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, index, i| {
        if (op != .param or index != 0) continue;
        const claim = f.borrow(@intCast(i)) orelse return 0;
        return if (claim.made) @intCast(@min(claim.whole(), 127)) else 0;
    }
    return 0;
}

const PtrOrigin = enum { local, arg0, other };

/// `at` is the distance behind the first argument, if it is known.
const Origin = struct { of: PtrOrigin, at: ?u64 = null };

fn ptrOrigin(f: *const ssa.Function, ptr: Id) Origin {
    const memory = @import("memory_ssa.zig");
    const place = memory.Place.of(f, ptr, true);
    const x = f.insts.get(place.from);
    if (x.op == .stack_alloc) return .{ .of = .local };
    if (x.op != .param or x.aux != 0) return .{ .of = .other };
    if (place.known) return .{ .of = .arg0, .at = place.at };
    return .{ .of = if (memory.Access.isPointer(f, place.from)) .arg0 else .other };
}

/// The bytes behind the first argument that a function writes.
const Written = struct {
    first: u64 = std.math.maxInt(u64),
    end: u64 = 0,
    lost: bool = false,

    fn add(w: *Written, at: ?u64, width: u64) void {
        const first = at orelse return w.lose();
        if (width == 0) return;
        if (first > 255 or width > 255 - first) return w.lose();
        w.first = @min(w.first, first);
        w.end = @max(w.end, first + width);
    }

    fn lose(w: *Written) void {
        w.lost = true;
    }

    fn tell(w: Written, out: *Attrs) void {
        if (!out.writes_only_arg0 or w.lost or w.end == 0 or w.end > 255) return;
        out.written_first = @intCast(w.first);
        out.written_end = @intCast(w.end);
    }
};

fn analyze(f: *const ssa.Function, module: *const ssa.Module, facts: ssa.CalleeFacts, unknown: Attrs) Attrs {
    if (f.machine != null or f.blocks.items.len == 0 or f.convention != .system) return unknown;
    const is_pair = f.ret_type.isPair();
    var out = unknown;
    out.pure = !is_pair;
    out.readonly = !is_pair;
    out.writes_only_arg0 = true;
    out.nounwind = true;
    out.removable = !is_pair and !f.attrs.noreturn_;
    var written: Written = .{};
    const ops = f.insts.items(.op);
    // Forward edges give a cheap termination proof. Even a side-effect-free
    // loop must run when its result is unused.
    for (f.blocks.items, 0..) |block, index| {
        if (block.inst_end <= block.inst_start or block.inst_end > ops.len) return unknown;
        const end = block.inst_end - 1;
        switch (ops[end].terminator() orelse return unknown) {
            .ret => {},
            .jump, .branch => {
                for (f.insts.get(end).edges()) |target| {
                    if (target != ssa.NONE and (target <= index or target >= f.blocks.items.len)) out.removable = false;
                }
            },
            .trap => {
                out.pure = false;
                out.nounwind = false;
                out.removable = false;
            },
            .unwind => return unknown,
        }
    }
    for (f.blocks.items) |block| {
        const is_trap_blk = ops[block.inst_end - 1] == .trap;
        for (block.inst_start..block.inst_end) |idx| {
            const op = ops[idx];
            const lhs = f.insts.items(.lhs)[idx];
            const target = f.insts.items(.aux)[idx];
            switch (op) {
                .block, .branch, .jump, .ret, .phi, .param, .nop, .copy, .const_u64, .reinterpret, .select, .gep => {},
                .str_ptr, .global_addr, .extern_addr, .fn_ptr, .stack_alloc => {},
                .v128,
                .add,
                .sub,
                .mul,
                .umulh,
                .smulh,
                .adds_c,
                .subs_b,
                .bit_and,
                .bit_or,
                .bit_xor,
                .shl,
                .lsr,
                .asr,
                .ror,
                .ror32,
                => {},
                .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => {},
                .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .fneg, .fsqrt => {},
                .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .float_resize => {},
                .trap => {
                    out.pure = false;
                    out.nounwind = false;
                    out.removable = false;
                },
                .call => {
                    if (is_trap_blk) {
                        out.pure = false;
                        out.nounwind = false;
                        out.removable = false;
                        continue;
                    }
                    if (target >= facts.len) return unknown;
                    const callee = facts[target];
                    if (callee.noreturn_) {
                        out.pure = false;
                        out.nounwind = false;
                        out.removable = false;
                    } else {
                        out.pure = out.pure and callee.pure;
                        out.nounwind = out.nounwind and callee.nounwind;
                        out.removable = out.removable and callee.removable;
                        if (callee.readonly) {
                            // Read-only callee preserves both readonly and writes_only_arg0.
                        } else if (callee.writes_only_arg0) {
                            const cargs = f.callArgsOf(idx);
                            const place: Origin = if (cargs.len >= 1) ptrOrigin(f, cargs[0]) else .{ .of = .other };
                            const orig = place.of;
                            if (orig != .local) out.readonly = false;
                            if (orig == .arg0) {
                                // The first operand of a call with two results is the caller's slot, not an argument.
                                if (callee.written_end == 0 or f.insts.items(.ty)[idx].isPair()) {
                                    written.lose();
                                } else {
                                    written.add(
                                        if (place.at) |n| n +| callee.written_first else null,
                                        callee.written_end - callee.written_first,
                                    );
                                }
                            }
                            if (orig == .other or (is_pair and orig == .arg0)) out.writes_only_arg0 = false;
                        } else {
                            out.readonly = false;
                            out.writes_only_arg0 = false;
                        }
                    }
                },
                .load8, .load16, .load32, .load64, .load128, .peek128, .memchr => {
                    out.pure = false;
                    out.removable = false;
                },
                .store8, .store16, .store32, .store64, .store128 => {
                    out.pure = false;
                    out.removable = false;
                    const place = ptrOrigin(f, lhs);
                    switch (place.of) {
                        .local => {},
                        .arg0 => {
                            written.add(if (place.at) |n| n +| target else null, op.accessWidth());
                            out.readonly = false;
                            if (is_pair) out.writes_only_arg0 = false;
                        },
                        .other => {
                            out.readonly = false;
                            out.writes_only_arg0 = false;
                        },
                    }
                },
                .vector => {
                    out.pure = false;
                    out.readonly = false;
                    out.writes_only_arg0 = false;
                    out.removable = false;
                },
                // Division can trap even though it neither unwinds nor touches memory.
                .udiv, .sdiv, .urem => out.removable = false,
                // Removable would let a call of it run before the test that the processor has the instruction.
                .encoded => out.removable = false,
                .call_indirect => {
                    if (f.unwinds(idx)) return unknown;
                    // Blaze guarantees canonical C-library semantics for `derived.library` (see `derived.zig` & `cfg.zig`).
                    const kind = derived.library(module, f, idx) orelse return unknown;
                    out.pure = false;
                    out.removable = false;
                    if (kind == .memcmp) continue;
                    const cargs = f.callArgsOf(idx);
                    const place: Origin = if (cargs.len >= 1) ptrOrigin(f, cargs[0]) else .{ .of = .other };
                    switch (place.of) {
                        .local => {},
                        .arg0 => {
                            if (cargs.len >= 3 and f.insts.items(.op)[cargs[2]] == .const_u64) {
                                const len = f.constValueAt(cargs[2]);
                                if (len != 0) written.add(place.at, len);
                            } else written.lose();
                            out.readonly = false;
                            if (is_pair) out.writes_only_arg0 = false;
                        },
                        .other => {
                            out.readonly = false;
                            out.writes_only_arg0 = false;
                        },
                    }
                },
                .argument_area, .thread_addr => return unknown,
                .caught,
                .unwind,
                .syscall,
                .sfi_load8,
                .sfi_load64,
                .sfi_store8,
                .sfi_store64,
                => return unknown,
                .atomic_load, .atomic_store, .atomic_cas, .atomic_fence, .atomic_rmw_xchg => return unknown,
                .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor => return unknown,
            }
        }
    }
    written.tell(&out);
    return out;
}

/// `Attributes.lent` and `Attributes.unwritten`.
fn borrows(
    f: *const ssa.Function,
    module: *const ssa.Module,
    facts: ssa.CalleeFacts,
    from: []derived.Mask,
    out: *Attrs,
) void {
    if (f.machine != null or f.blocks.items.len == 0 or f.convention != .system) return;
    // A parameter without an instruction is one that nobody reads, such as the `&self` of an allocator without fields.
    const all: derived.Mask = (@as(derived.Mask, 1) << @min(f.param_count, 32)) - 1;
    for (f.insts.items(.op), f.insts.items(.aux), from) |op, aux, *mask| {
        if (op == .argument_area) return;
        mask.* = if (op == .param and aux < 32) @as(derived.Mask, 1) << @intCast(aux) else 0;
    }
    derived.spread(f, module, from);
    const fate = derived.fate(f, module, facts, from);
    out.lent = @truncate(all & ~fate.kept);
    out.unwritten = @truncate(all & ~fate.kept & ~fate.written);
}

const Access = @import("memory_ssa.zig").Access;
const Id = ssa.ValueId;

/// The instruction ids refer to the unmodified function. A barrier names
/// a missing proof, not a claim that every execution observes both effects.
pub const Edge = struct {
    before: Id,
    after: Id,
    reason: enum {
        value,
        overlap,
        possible_alias,
        fault,
        call,
        capability,
        row,
        control,
        floating_environment,
        observable,
    },
};

pub const Answer = union(enum) {
    ordered: []const Edge,
    independent,
    missing_line,
    control_flow,
    limit,
};

/// Query the implicit graph without building a quadratic table. The caller
/// owns an ordered path. Zero is reserved for instructions without a line.
pub fn whyOrdered(
    a: Allocator,
    module: *const ssa.Module,
    function: ssa.FnId,
    lines: []const u32,
    left: u32,
    right: u32,
) !Answer {
    return explain(a, module, &module.functions.items[function], lines, left, right, .{});
}

/// Source observations can veto motion. Empty rows never certify a call.
pub const Observations = struct {
    rows: []const u10 = &.{},
    capabilities: []const u16 = &.{},
};

pub fn explain(
    a: Allocator,
    module: *const ssa.Module,
    f: *const ssa.Function,
    lines: []const u32,
    left: u32,
    right: u32,
    observations: Observations,
) !Answer {
    std.debug.assert(f.insts.len == lines.len);
    if (left == 0 or right == 0 or left == right) return .missing_line;
    var first: usize = lines.len;
    var last: usize = 0;
    var found_left = false;
    var found_right = false;
    for (lines, 0..) |line, i| {
        if (line != left and line != right) continue;
        first = @min(first, i);
        last = i;
        found_left = found_left or line == left;
        found_right = found_right or line == right;
    }
    if (!found_left or !found_right) return .missing_line;
    if (last - first >= 1024) return .limit;
    for (f.blocks.items, 0..) |block, index| {
        if (block.inst_end <= first or block.inst_end > last) continue;
        const term = f.insts.get(block.inst_end - 1);
        if (term.op != .jump or term.aux != index + 1 or f.blocks.items[index + 1].preds_len != 1) return .control_flow;
    }
    const facts = try infer(a, module);
    defer a.free(facts);
    const graph = Graph{
        .f = f,
        .facts = facts,
        .lines = lines[first .. last + 1],
        .base = @intCast(first),
        .observations = observations,
    };
    const parents = try a.alloc(?Edge, graph.lines.len);
    defer a.free(parents);
    if (try graph.path(a, parents, left, right)) |p| return .{ .ordered = p };
    if (try graph.path(a, parents, right, left)) |p| return .{ .ordered = p };
    return .independent;
}

const Graph = struct {
    f: *const ssa.Function,
    facts: []const Attrs,
    observations: Observations,
    lines: []const u32,
    base: Id,

    fn path(g: Graph, a: Allocator, parents: []?Edge, from: u32, to: u32) !?[]const Edge {
        @memset(parents, null);
        for (g.lines, 0..) |line, j| {
            if (line == from) continue;
            for (g.lines[0..j], 0..) |prior, i| {
                if (prior != from and parents[i] == null) continue;
                parents[j] = g.edge(g.base + @as(Id, @intCast(i)), g.base + @as(Id, @intCast(j))) orelse continue;
                if (line != to) break;
                var count: usize = 0;
                var k = j;
                while (parents[k]) |e| {
                    std.debug.assert(e.before < e.after);
                    k = e.before - g.base;
                    count += 1;
                }
                const result = try a.alloc(Edge, count);
                k = j;
                while (parents[k]) |e| {
                    count -= 1;
                    result[count] = e;
                    k = e.before - g.base;
                }
                return result;
            }
        }
        return null;
    }

    fn edge(g: Graph, i: Id, j: Id) ?Edge {
        const x = g.f.insts.get(i);
        const y = g.f.insts.get(j);
        const uses = switch (y.op.operands()) {
            .none => false,
            .lhs => y.lhs == i,
            .pair => y.lhs == i or y.rhs == i,
            .triple => y.lhs == i or y.rhs == i or y.aux == i,
            .arguments, .indirect => (y.op == .call_indirect and y.aux == i) or
                std.mem.findScalar(Id, g.f.callArgsOf(j), i) != null,
        };
        var result = Edge{ .before = i, .after = j, .reason = .value };
        if (uses) return result;
        const before = g.effect(i, x) orelse return null;
        const after = g.effect(j, y) orelse return null;
        result.reason = if (before == .observable) after else before;
        if (x.op.accessWidth() != 0 and y.op.accessWidth() != 0) {
            const p = address(g.f, x);
            const q = address(g.f, y);
            if ((x.op.isStore() or y.op.isStore()) and p.overlapsExact(q, g.f)) {
                result.reason = if (p.ptr == q.ptr) .overlap else .possible_alias;
            } else if (safe(g.f, p) and safe(g.f, q)) return null else result.reason = .fault;
        }
        return result;
    }

    fn address(f: *const ssa.Function, inst: ssa.Inst) Access {
        return Access.init(f, inst.lhs, if (inst.op.isStore()) inst.aux else inst.rhs, inst.op.accessWidth());
    }

    fn safe(f: *const ssa.Function, addr: Access) bool {
        if (addr.base == .slot or addr.safe(f)) return true;
        const proof = f.borrow(addr.ptr) orelse return false;
        return @as(u64, addr.offset) + addr.width <= proof.whole();
    }

    fn effect(g: Graph, i: Id, inst: ssa.Inst) ?@FieldType(Edge, "reason") {
        return switch (inst.op) {
            .block, .jump, .phi, .param, .nop, .copy, .const_u64, .reinterpret, .select, .gep, .v128 => null,
            .add,
            .sub,
            .mul,
            .umulh,
            .smulh,
            .adds_c,
            .subs_b,
            .bit_and,
            .bit_or,
            .bit_xor,
            .shl,
            .lsr,
            .asr,
            .ror,
            .ror32,
            => null,
            .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => null,
            .str_ptr, .global_addr, .extern_addr, .thread_addr, .fn_ptr => null,
            .branch, .ret, .unwind, .trap => .control,
            .call => blk: {
                const obs = g.observations;
                if (inst.aux < obs.capabilities.len and obs.capabilities[inst.aux] != 0) break :blk .capability;
                if (inst.aux < obs.rows.len and obs.rows[inst.aux] != 0) break :blk .row;
                break :blk if (Attrs.movable(g.facts, g.f, i)) null else .call;
            },
            .call_indirect => .call,
            .udiv,
            .sdiv,
            .urem,
            .encoded,
            .memchr,
            .peek128,
            .sfi_load8,
            .sfi_load64,
            .sfi_store8,
            .sfi_store64,
            => .fault,
            .load8,
            .load16,
            .load32,
            .load64,
            .load128,
            .store8,
            .store16,
            .store32,
            .store64,
            .store128,
            => .observable,
            .stack_alloc, .argument_area, .vector, .caught, .syscall => .observable,
            .atomic_load, .atomic_store, .atomic_cas, .atomic_fence, .atomic_rmw_xchg => .observable,
            .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor => .observable,
            .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .fneg, .fsqrt => .floating_environment,
            .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .float_resize => .floating_environment,
        };
    }
};

test "a function tells which bytes behind its first argument it writes" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    // Two fields, the same through a call for a part of a larger value, and a place that is not known.
    for (0..3) |k| {
        var b = try ssa.SsaBuilder.init(a, "writes", &.{ .ptr, .u64 }, .void);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const n = try b.param(1);
        switch (k) {
            0 => {
                try b.store32(p, n, 8);
                try b.store64(try b.add(p, try b.constU64(16)), n, 0);
            },
            1 => _ = try b.call(0, .void, &.{ try b.add(p, try b.constU64(32)), n }),
            else => try b.store64(try b.gep(p, n, 8), n, 0),
        }
        try b.ret(null);
        try m.functions.append(a, try b.finish());
    }
    const facts = try infer(a, &m);
    for (facts, [_][2]u8{ .{ 8, 24 }, .{ 40, 56 }, .{ 0, 0 } }) |fact, range| {
        try t.expect(fact.writes_only_arg0);
        try t.expectEqual(range, [2]u8{ fact.written_first, fact.written_end });
    }
}

test "a function tells which addresses it does not keep" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    // Reads one, stores the other's address, returns the last; then gives all three to that function; then a loop.
    for (0..3) |k| {
        var b = try ssa.SsaBuilder.init(a, "keeps", &.{ .ptr, .ptr, .ptr }, .ptr);
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const p = [_]ssa.ValueId{ try b.param(0), try b.param(1), try b.param(2) };
        switch (k) {
            0 => {
                try b.store64(p[0], try b.add(p[1], try b.load64(p[0], 8)), 0);
                try b.ret(try b.gep(p[2], try b.load64(p[0], 0), 8));
            },
            1 => try b.ret(try b.call(0, .ptr, &.{ p[1], p[2], p[0] })),
            else => {
                const head = try b.createBlock();
                const exit = try b.createBlock();
                try b.writeVar(0, entry, p[0]);
                try b.jump(head);
                b.switchToBlock(head);
                const at = try b.readVar(0, head);
                try b.writeVar(0, head, try b.add(at, try b.load64(p[1], 0)));
                try b.branch(try b.cmp(.cmp_ult, at, p[1]), head, exit);
                try b.sealBlock(head);
                b.switchToBlock(exit);
                try b.sealBlock(exit);
                try b.ret(try b.readVar(0, exit));
            },
        }
        try m.functions.append(a, try b.finish());
    }
    // One that does not look at what it gets.
    var idle = try ssa.SsaBuilder.init(a, "idle", &.{ .ptr, .ptr, .ptr }, .ptr);
    const only = try idle.createBlock();
    idle.switchToBlock(only);
    try idle.sealBlock(only);
    try idle.ret(try idle.param(1));
    try m.functions.append(a, try idle.finish());
    // The third one loses its first parameter, which it returns, and only reads by way of the others.
    for (try infer(a, &m), [_]u16{ 0b001, 0b010, 0b110, 0b101 }, [_]u16{ 0, 0, 0b110, 0b101 }) |fact, kept, read| {
        try t.expectEqual(kept, fact.lent);
        try t.expectEqual(read, fact.unwritten);
    }
}

test "effects infers readonly, nounwind, and arg0 write ranges through memcmp/memcpy/memset" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    const s_memcmp = try m.internExternSym(a, "memcmp");
    const s_memcpy = try m.internExternSym(a, "memcpy");
    const s_memset = try m.internExternSym(a, "memset");
    const s_unknown = try m.internExternSym(a, "custom_fn");
    // 0: memcmp -> readonly + nounwind + writes_only_arg0
    // 1: memcpy into local stack_alloc -> readonly + nounwind + writes_only_arg0
    // 2: memcpy into arg0 + 8 (len 16) -> !readonly + nounwind + writes_only_arg0 + [8, 24)
    // 3: memset into arg1 -> !readonly + nounwind + !writes_only_arg0
    // 4: unknown extern call_indirect -> unknown
    for (0..5) |k| {
        var b = try ssa.SsaBuilder.init(a, "lib", &.{ .ptr, .ptr, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const n = try b.param(2);
        const slot = try b.stackAlloc(16, 8);
        const res = switch (k) {
            0 => try b.callIndirect(try b.externAddr(s_memcmp), .u64, &.{ p0, p1, n }),
            1 => try b.callIndirect(try b.externAddr(s_memcpy), .u64, &.{ slot, p0, try b.constU64(16) }),
            2 => try b.callIndirect(
                try b.externAddr(s_memcpy),
                .u64,
                &.{ try b.add(p0, try b.constU64(8)), p1, try b.constU64(16) },
            ),
            3 => try b.callIndirect(try b.externAddr(s_memset), .u64, &.{ p1, try b.constU64(0), try b.constU64(16) }),
            else => try b.callIndirect(try b.externAddr(s_unknown), .u64, &.{ p0, p1, n }),
        };
        try b.ret(res);
        try m.functions.append(a, try b.finish());
    }
    const facts = try infer(a, &m);
    try t.expect(facts[0].readonly and facts[0].nounwind and facts[0].writes_only_arg0);
    try t.expect(facts[1].readonly and facts[1].nounwind and facts[1].writes_only_arg0);
    try t.expect(!facts[2].readonly and facts[2].nounwind and facts[2].writes_only_arg0);
    try t.expectEqual([2]u8{ 8, 24 }, [2]u8{ facts[2].written_first, facts[2].written_end });
    try t.expect(!facts[3].readonly and facts[3].nounwind and !facts[3].writes_only_arg0);
    try t.expect(!facts[4].readonly and !facts[4].nounwind and !facts[4].writes_only_arg0);

    // Boundary lengths on C-library arg0 writes: 0, 247 (8+247=255), 248 (overflows 255), maxInt(u64) (no u64
    // overflow).
    var m2: ssa.Module = .{};
    const s_set2 = try m2.internExternSym(a, "memset");
    const lens = [_]u64{ 0, 247, 248, std.math.maxInt(u64) };
    for (lens) |len| {
        var b = try ssa.SsaBuilder.init(a, "len_bound", &.{.ptr}, .u64);
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const res = try b.callIndirect(
            try b.externAddr(s_set2),
            .u64,
            &.{ try b.add(p0, try b.constU64(8)), try b.constU64(0), try b.constU64(len) },
        );
        try b.ret(res);
        try m2.functions.append(a, try b.finish());
    }
    const f2 = try infer(a, &m2);
    try t.expectEqual([2]u8{ 0, 0 }, [2]u8{ f2[0].written_first, f2[0].written_end });
    try t.expectEqual([2]u8{ 8, 255 }, [2]u8{ f2[1].written_first, f2[1].written_end });
    try t.expectEqual([2]u8{ 0, 0 }, [2]u8{ f2[2].written_first, f2[2].written_end });
    try t.expectEqual([2]u8{ 0, 0 }, [2]u8{ f2[3].written_first, f2[3].written_end });
    for (f2) |fact| try t.expect(fact.writes_only_arg0 and fact.nounwind and !fact.readonly);

    // Calling a callee with unknown arg0 range (`written_end == 0`) followed by a known store must keep range lost!
    var m3: ssa.Module = .{};
    {
        var inner = try ssa.SsaBuilder.init(a, "inner", &.{ .ptr, .u64 }, .void);
        inner.switchToBlock(try inner.createBlock());
        const p = try inner.param(0);
        const idx = try inner.param(1);
        try inner.store64(try inner.gep(p, idx, 8), try inner.constU64(42), 0);
        try inner.ret(null);
        try m3.functions.append(a, try inner.finish());
    }
    {
        var wrap = try ssa.SsaBuilder.init(a, "wrapper", &.{ .ptr, .u64 }, .void);
        wrap.switchToBlock(try wrap.createBlock());
        const p = try wrap.param(0);
        const idx = try wrap.param(1);
        _ = try wrap.call(0, .void, &.{ p, idx });
        try wrap.store64(p, try wrap.constU64(1), 0);
        try wrap.ret(null);
        try m3.functions.append(a, try wrap.finish());
    }
    const f3 = try infer(a, &m3);
    try t.expect(f3[1].writes_only_arg0);
    try t.expectEqual([2]u8{ 0, 0 }, [2]u8{ f3[1].written_first, f3[1].written_end });
}
