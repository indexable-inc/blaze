//! Immutable facts for one optimization batch. Incoming flags never prove effects.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Attrs = ssa.Attributes;

/// An explicit stack bounds depth even for long call chains. An edge to an
/// unfinished ancestor sees no guarantees, so cycles cannot prove themselves.
pub fn infer(a: std.mem.Allocator, module: *const ssa.Module) !ssa.CalleeFacts {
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
    const from = try a.alloc(u32, most);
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
                facts[frame.id] = analyze(f, facts, facts[frame.id]);
                borrows(f, facts, from[0..f.insts.len], &facts[frame.id]);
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
        if (first > 255) return w.lose();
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

fn analyze(f: *const ssa.Function, facts: ssa.CalleeFacts, unknown: Attrs) Attrs {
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
                .str_ptr, .global_addr, .fn_ptr, .stack_alloc => {},
                .v128, .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .ror, .ror32 => {},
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
                                const at = if (callee.written_end == 0 or f.insts.items(.ty)[idx].isPair()) null else place.at;
                                written.add(if (at) |n| n +| callee.written_first else null, callee.written_end - callee.written_first);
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
                .argument_area, .extern_addr, .thread_addr => return unknown,
                .caught, .unwind, .call_indirect, .syscall, .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => return unknown,
                .atomic_load, .atomic_store, .atomic_cas, .atomic_fence, .atomic_rmw_xchg => return unknown,
                .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor => return unknown,
            }
        }
    }
    written.tell(&out);
    return out;
}

/// `Attributes.lent` and `Attributes.unwritten`. `from` says of each value from which parameters it may be an address.
/// A comparison tells one bit of an address, and what is loaded is no address of the place itself unless somebody stored
/// that, which counts. Everything else that is computed from an address may be one.
fn borrows(f: *const ssa.Function, facts: ssa.CalleeFacts, from: []u32, out: *Attrs) void {
    if (f.machine != null or f.blocks.items.len == 0 or f.convention != .system) return;
    const ops = f.insts.items(.op);
    @memset(from, 0);
    var all: u32 = 0;
    var changed = true;
    while (changed) {
        changed = false;
        for (ops, 0..) |op, i| {
            const now: u32 = switch (op) {
                .param => if (f.insts.items(.aux)[i] < 32) @as(u32, 1) << @intCast(f.insts.items(.aux)[i]) else 0,
                .argument_area => return,
                .phi, .copy, .reinterpret, .select, .gep, .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .ror, .ror32, .udiv, .sdiv, .urem => of: {
                    var mask: u32 = 0;
                    var inputs = f.operands(i);
                    while (inputs.next()) |input| mask |= from[input.value];
                    break :of mask;
                },
                else => 0,
            };
            changed = changed or now & ~from[i] != 0;
            from[i] |= now;
            if (op == .param) all |= now;
        }
    }
    var kept: u32 = 0;
    var written: u32 = 0;
    for (ops, 0..) |op, i| switch (op) {
        .block, .param, .phi, .copy, .reinterpret, .select, .gep, .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .ror, .ror32, .udiv, .sdiv, .urem => {},
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .branch, .load8, .load16, .load32, .load64, .load128 => {},
        .store8, .store16, .store32, .store64, .store128 => {
            kept |= from[f.insts.items(.rhs)[i]];
            written |= from[f.insts.items(.lhs)[i]];
        },
        else => {
            var inputs = f.operands(i);
            var k: usize = 0;
            while (inputs.next()) |input| : (k += 1) {
                if (op != .call or !Attrs.takes(facts, .lent, f, i, k)) kept |= from[input.value];
                if (op != .call or !Attrs.takes(facts, .unwritten, f, i, k)) written |= from[input.value];
            }
        },
    };
    out.lent = @truncate(all & ~kept);
    out.unwritten = @truncate(all & ~kept & ~written);
}

const Access = @import("memory_ssa.zig").Access;
const Id = ssa.ValueId;

/// The instruction ids refer to the unmodified function. A barrier names
/// a missing proof, not a claim that every execution observes both effects.
pub const Edge = struct {
    before: Id,
    after: Id,
    reason: enum { value, overlap, possible_alias, fault, call, capability, row, control, floating_environment, observable },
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
pub fn whyOrdered(a: std.mem.Allocator, module: *const ssa.Module, function: ssa.FnId, lines: []const u32, left: u32, right: u32) !Answer {
    return explain(a, module, &module.functions.items[function], lines, left, right, .{});
}

/// Source observations can veto motion. Empty rows never certify a call.
pub const Observations = struct {
    rows: []const u10 = &.{},
    capabilities: []const u16 = &.{},
};

pub fn explain(a: std.mem.Allocator, module: *const ssa.Module, f: *const ssa.Function, lines: []const u32, left: u32, right: u32, observations: Observations) !Answer {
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
    const graph = Graph{ .f = f, .facts = facts, .lines = lines[first .. last + 1], .base = @intCast(first), .observations = observations };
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

    fn path(g: Graph, a: std.mem.Allocator, parents: []?Edge, from: u32, to: u32) !?[]const Edge {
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
            .arguments, .indirect => (y.op == .call_indirect and y.aux == i) or std.mem.findScalar(Id, g.f.callArgsOf(j), i) != null,
        };
        var result = Edge{ .before = i, .after = j, .reason = .value };
        if (uses) return result;
        const before = g.effect(i, x) orelse return null;
        const after = g.effect(j, y) orelse return null;
        result.reason = if (before == .observable) after else before;
        if (x.op.accessWidth() != 0 and y.op.accessWidth() != 0) {
            const p = address(g.f, x);
            const q = address(g.f, y);
            if ((x.op.isStore() or y.op.isStore()) and p.overlaps(q, g.f)) {
                result.reason = if (p.ptr == q.ptr) .overlap else .possible_alias;
            } else if (safe(g.f, p) and safe(g.f, q)) return null else result.reason = .fault;
        }
        return result;
    }

    fn address(f: *const ssa.Function, inst: ssa.Inst) Access {
        return Access.init(f, inst.lhs, if (inst.op.isStore()) inst.aux else inst.rhs, inst.op.accessWidth());
    }

    fn safe(f: *const ssa.Function, addr: Access) bool {
        if (addr.base == .slot) return true;
        const proof = f.borrow(addr.ptr) orelse return false;
        return @as(u64, addr.offset) + addr.width <= proof.whole();
    }

    fn effect(g: Graph, i: Id, inst: ssa.Inst) ?@FieldType(Edge, "reason") {
        return switch (inst.op) {
            .block, .jump, .phi, .param, .nop, .copy, .const_u64, .reinterpret, .select, .gep, .v128 => null,
            .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .ror, .ror32 => null,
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
            .udiv, .sdiv, .urem, .encoded, .memchr, .peek128, .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => .fault,
            .load8, .load16, .load32, .load64, .load128, .store8, .store16, .store32, .store64, .store128 => .observable,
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
    // The last one loses its first parameter, which it returns, and only reads by way of the others.
    for (try infer(a, &m), [_]u16{ 0b001, 0b010, 0b110 }, [_]u16{ 0, 0, 0b110 }) |fact, kept, read| {
        try t.expectEqual(kept, fact.lent);
        try t.expectEqual(read, fact.unwritten);
    }
}
