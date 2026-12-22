const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const layout = @import("../layout/mod.zig");
const lower = @import("lower.zig");
const places = @import("places.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const C = lower.Context;
const V = ssa.ValueId;
pub const length = @import("../layout/query.zig").length;

pub fn shape(ts: ty.Types, t: ty.Ty) !layout.Layout {
    const arr = ts.get(t).array;
    if (ts.tag(arr.elem) != .prim) return error.GapArrayElement;
    _ = try places.width(ts, arr.elem, null);
    return layout.array(layout.primitive(ts.get(arr.elem).prim), try length(ts, arr.len));
}

pub const Index = union(enum) {
    dynamic: g.Local,
    from_end: u32,
    fixed: u64,

    pub fn of(c: *C, t: ty.Ty, p: g.Projection) !Index {
        if (c.ts.tag(t) == .slice) {
            _ = try places.width(c.ts, c.ts.get(t).slice.elem, c.records);
            if (p == .constant_index) {
                const ci = p.constant_index;
                if (ci.from_end and ci.offset == 0) return error.InvalidIndex;
                return if (ci.from_end) .{ .from_end = ci.offset } else .{ .fixed = ci.offset };
            }
        } else if (c.ts.tag(t) != .array) return error.GapIndexProjection;
        if (c.ts.tag(t) == .array) _ = try shape(c.ts, t);
        switch (p) {
            .index => |local| {
                if (@backingInt(local) >= c.body.locals.len or c.body.locals[@backingInt(local)].ty != ty.Ty.prim(.usize)) return error.InvalidIndex;
                return .{ .dynamic = local };
            },
            .constant_index => |idx| {
                const n = try length(c.ts, c.ts.get(t).array.len);
                if (idx.min_len > n or idx.offset > n) return error.InvalidIndex;
                const off = if (idx.from_end) n - idx.offset else idx.offset;
                if (off >= n) return error.InvalidIndex;
                return .{ .fixed = off };
            },
            else => return error.InvalidIndex,
        }
    }
    pub fn address(index: Index, c: *C, base: V, slot: places.Slot) !V {
        const t = slot.t;
        const i = switch (index) {
            .from_end => |n| try c.b.sub(try slot.length(c), try c.b.constU64(n)),
            .fixed => |i| try c.b.constU64(i),
            .dynamic => |l| try c.read(@backingInt(l) * lower.stride),
        };
        const size = try places.width(c.ts, t, c.records);
        return c.b.add(base, if (size == 1) i else try c.b.mul(i, try c.b.constU64(size)));
    }
};

pub fn assign(c: *C, dest: places.Slot, r: g.Rvalue) !void {
    const arr = c.ts.get(dest.t).array;
    const n = try length(c.ts, arr.len);
    const shape_info = try shape(c.ts, dest.t);
    const base = try dest.address(c);
    const b = c.b;
    switch (r) {
        .aggregate => |ag| {
            if (ag.kind != .array or ag.kind.array != arr.elem or ag.fields.len != n) return error.InvalidArrayAggregate;
            const fields = try lower.range(g.Operand, c.body.operands, ag.fields);
            // Read every operand before any store: a permutation may alias its destination.
            try c.scratch.resize(b.allocator, fields.len);
            for (fields, c.scratch.items) |op, *v| {
                if (try c.operandType(op) != arr.elem) return error.InvalidArrayElement;
                v.* = try c.operand(op);
            }
            const size = try places.width(c.ts, arr.elem, c.records);
            for (c.scratch.items, 0..) |v, i| {
                if (i * size > std.math.maxInt(u24)) return error.ArrayOffsetTooLarge;
                try (try places.Home.init(c, arr.elem, base, @intCast(i * size))).store(b, v);
            }
        },
        .repeat => |rep| {
            if (try c.operandType(rep.value) != arr.elem or try length(c.ts, rep.len) != n) return error.InvalidRepeat;
            const v = try c.operand(rep.value);
            if (n != 0) try transfer(c, base, arr.elem, n, .{ .fill = v });
        },
        .use => |op| {
            const src = switch (op) {
                .copy, .move => |p| try c.slot(p),
                .constant => |k| {
                    if (k.ty != dest.t) return error.InvalidArrayAssignment;
                    return copyBytes(c, base, try lower.constants.composite(c, k), shape_info.size);
                },
            };
            if (src.t != dest.t) return error.InvalidArrayAssignment;
            try copyBytes(c, base, try src.address(c), shape_info.size);
        },
        else => return error.GapArrayValue,
    }
}

/// Copy a whole value. The source is the destination itself or disjoint from it.
pub fn copyBytes(c: *C, dest: V, src: V, size: u64) !void {
    const b = c.b;
    var at: u64 = 0;
    if (size > 128) {
        at = size & ~@as(u64, 7);
        try transferBytes(c, dest, .prim(.u64), try b.constU64(at), .{ .copy = src }, false);
    }
    while (at < size) {
        const unit: u8 = if (size - at >= 8) 8 else if (size - at >= 4) 4 else if (size - at >= 2) 2 else 1;
        const home: places.Home = .{ .base = src, .offset = @intCast(at), .size = unit };
        try (places.Home{ .base = dest, .offset = @intCast(at), .size = unit }).store(b, try home.load(b));
        at += unit;
    }
}

const Source = union(enum) { fill: V, copy: V };
fn transfer(c: *C, dest: V, elem: ty.Ty, n: u64, source: Source) !void {
    const b = c.b;
    const size = try places.width(c.ts, elem, c.records);
    const bytes = try b.constU64(n * size);
    return transferBytes(c, dest, elem, bytes, source, false);
}

fn transferBytes(c: *C, dest: V, elem: ty.Ty, bytes: V, source: Source, nonoverlapping: bool) !void {
    const b = c.b;
    const step = try b.constU64(try places.width(c.ts, elem, c.records));
    const z = try b.constU64(0);
    const head = try b.createBlock();
    const exit = try b.createBlock();
    const reverse = if (!nonoverlapping and source == .copy) try b.cmp(.cmp_ult, source.copy, dest) else ssa.NONE;
    const var_id: u32 = @intCast(c.body.locals.len * lower.stride);
    try b.writeVar(var_id, b.current_block, z);
    if (nonoverlapping) try b.branch(try b.cmp(.cmp_eq, bytes, z), exit, head) else try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(var_id, head);
    const next = try b.add(i, step);
    const offset = if (reverse == ssa.NONE) i else try b.select(.u64, reverse, try b.sub(bytes, next), i);
    const v = switch (source) {
        .fill => |value| value,
        .copy => |base| try (try places.Home.init(c, elem, try b.add(base, offset), 0)).load(b),
    };
    try (try places.Home.init(c, elem, try b.add(dest, offset), 0)).store(b, v);
    try b.writeVar(var_id, head, next);
    try b.branch(try b.cmp(.cmp_ult, next, bytes), head, exit);
    b.switchToBlock(exit);
}

test "rust.code array aggregate repeat indexed mutation and copy" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 2, .w1 = 0, .w2 = 0, .w3 = 0 } });
    for ([_]ty.Prim{ .u8, .u16, .u32, .u64, .f32, .f64 }) |prim| {
        const elem = ty.Ty.prim(prim);
        const arr = try ts.make(.{ .array = .{ .elem = elem, .len = len } });
        var body = try native.parse(a, "2 u64 u64 u64 bool usize u64 u64; 3 lt 1 2; 4 cast 3; 5 copy 1; 5 copy 2; 6 copy 5; 0 copy 6; ret");
        const locals = try a.dupe(g.LocalInfo, body.locals);
        body.locals = locals;
        for (locals[0..3]) |*l| l.ty = elem;
        locals[5].ty = arr;
        locals[6].ty = arr;
        const statements = try a.dupe(g.Statement, body.statements);
        body.statements = statements;
        body.projections = &.{ .{ .constant_index = .{ .min_len = 2, .offset = 1, .from_end = true } }, .{ .index = @fromBackingInt(4) } };
        statements[2].assign.value = .{ .repeat = .{ .value = .{ .copy = .of(@fromBackingInt(1)) }, .len = len } };
        statements[3].assign.place.path.len = 1;
        statements[5].assign.value.use.copy.path = .{ .start = 1, .len = 1 };
        try native.runCases(ts, &body, false);
        body.operands = &.{ .{ .copy = .of(@fromBackingInt(2)) }, .{ .copy = .of(@fromBackingInt(1)) } };
        statements[2].assign.value = .{ .aggregate = .{ .kind = .{ .array = elem }, .fields = .{ .len = 2 } } };
        statements[3].assign.value.use.copy.local = @fromBackingInt(1);
        try native.runCases(ts, &body, false);
    }
}

test "rust.code by-value array parameters and indirect returns share no writable storage" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const item = try ts.make(.{ .fn_def = .{ .def = .fromRaw(1), .args = .no_args } });
    const word = ty.Ty.prim(.u64);
    for ([_]u32{ 1, 2, 3, 31, 129 }) |n| {
        const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = n, .w1 = 0, .w2 = 0, .w3 = 0 } });
        const arr = try ts.make(.{ .array = .{ .elem = word, .len = len } });
        const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(&.{ .of(.ty, arr), .of(.ty, word), .of(.ty, arr) }), .abi = .empty, .flags = .{} } });
        var caller = try native.parse(a, "2 u64 u64 u64 u64 u64; 3 copy 1; goto 1; 0 sub 3 4; ret");
        var callee = try native.parse(a, "2 u64 u64 u64; 1 copy 2; 0 copy 1; ret");
        const locals = try a.dupe(g.LocalInfo, caller.locals);
        caller.locals = locals;
        locals[3].ty = arr;
        locals[4].ty = arr;
        const params = try a.dupe(g.LocalInfo, callee.locals);
        callee.locals = params;
        params[0].ty = arr;
        params[1].ty = arr;
        const projection = &[_]g.Projection{.{ .constant_index = .{ .min_len = 1, .offset = 1, .from_end = true } }};
        caller.projections = projection;
        callee.projections = projection;
        const cs = try a.dupe(g.Statement, callee.statements);
        callee.statements = cs;
        cs[0].assign.place.path.len = 1;
        const stmts = try a.dupe(g.Statement, caller.statements);
        caller.statements = stmts;
        stmts[0].assign.value = .{ .repeat = .{ .value = .{ .copy = .of(@fromBackingInt(1)) }, .len = len } };
        stmts[1].assign.value.binary.lhs.copy.path.len = 1;
        stmts[1].assign.value.binary.rhs.copy.path.len = 1;
        const blocks = try a.dupe(g.BlockInfo, caller.blocks);
        caller.blocks = blocks;
        caller.operands = &.{ .{ .copy = .of(@fromBackingInt(3)) }, .{ .copy = .of(@fromBackingInt(2)) } };
        blocks[0].terminator = .{ .call = .{ .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } }, .args = .{ .len = 2 }, .dest = .of(@fromBackingInt(4)), .target = @fromBackingInt(1), .unwind = .unreachable_ } };
        var module: ssa.Module = .{};
        const id = try module.addFunction(a, try lower.lower(a, ts, &callee));
        var instances: lower.calls.Instances = .{};
        try instances.put(a, item, .{ .id = id, .signature = sig });
        const entry = try module.addFunction(a, try lower.lowerWith(a, ts, &caller, .{ .instances = &instances }));
        var code = try native.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (u64, u64) callconv(.c) u64, entry);
        var bodies: lower.evaluator.Bodies = .{};
        try bodies.put(a, item, &callee);
        var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer scratch.deinit();
        var random = std.Random.DefaultPrng.init(n);
        const rng = random.random();
        for (0..2048) |_| {
            defer _ = scratch.reset(.retain_capacity);
            const x = rng.int(u64);
            const y = rng.int(u64);
            const expected = try lower.evaluator.evalProgram(scratch.allocator(), ts, &caller, &.{ x, y }, &bodies, 4096);
            try std.testing.expectEqual(@as(u128, x -% y), expected);
            try std.testing.expectEqual(expected, @as(u128, run(x, y)));
        }
    }
}

const eval = @import("eval.zig");
const Copy = @FieldType(g.Statement, "copy_nonoverlapping");

fn element(ts: ty.Types, table: ?*const places.records_api.Table, t: ty.Ty) !ty.Ty {
    if (ts.tag(t) != .ptr) return error.ExpectedRawPointer;
    const elem = try places.pointee(ts, t);
    if (@import("slices.zig").fat(ts, table, t)) return error.GapUnsizedElement;
    return elem;
}
fn stride(c: *C, elem: ty.Ty) !u64 {
    return switch (c.ts.get(elem)) {
        .prim => |p| layout.primitive(p).size,
        .array => (try shape(c.ts, elem)).size,
        .adt => (try places.records_api.lookup(c.records, elem)).info.size,
        .ref, .ptr => if (@import("slices.zig").fat(c.ts, c.records, elem)) 16 else try places.width(c.ts, elem, c.records),
        .fn_ptr => 8,
        .tuple => if (elem == ty.Ty.unit) 0 else (try places.records_api.lookup(c.records, elem)).info.size,
        else => error.GapPointerStride,
    };
}
pub fn offsetPointer(c: *C, t: ty.Ty, lhs: g.Operand, rhs: g.Operand) !V {
    const elem = try element(c.ts, c.records, t);
    if (try c.operandType(lhs) != t or try c.operandType(rhs) != ty.Ty.prim(.isize)) return error.PointerTypeMismatch;
    const size = try c.b.constU64(try stride(c, elem));
    return c.b.add(try c.operand(lhs), try c.b.mul(size, try c.operand(rhs)));
}
pub fn evalOffset(frame: *eval.Frame, dst: eval.Slot, lhs: g.Operand, rhs: g.Operand) !void {
    const elem = try element(frame.ts, frame.table, dst.t);
    const src = try frame.pointerOperand(lhs);
    if (src.t != dst.t) return error.PointerTypeMismatch;
    const base = try frame.mem.readPointer(src.address, 8);
    try frame.consume(lhs, src);
    const index = try frame.operand(rhs);
    if (index.t != ty.Ty.prim(.isize)) return error.PointerTypeMismatch;
    const i: i64 = @bitCast(@as(u64, @truncate(index.bits)));
    const delta = std.math.cast(i64, @as(i128, i) * (try frame.shape(elem)).size) orelse return error.PointerOffsetOverflow;
    try frame.mem.writePointer(dst.address, 8, try frame.mem.offset(base, delta));
}

fn copyType(ts: ty.Types, table: ?*const places.records_api.Table, from: ty.Ty, to: ty.Ty, count: ty.Ty) !ty.Ty {
    const elem = try element(ts, table, from);
    if (try element(ts, table, to) != elem or ts.get(to).ptr.mutability != .mut or count != ty.Ty.prim(.usize)) return error.InvalidCopy;
    return elem;
}
pub fn copyNonoverlapping(c: *C, op: Copy) !void {
    const elem = try copyType(c.ts, c.records, try c.operandType(op.from), try c.operandType(op.to), try c.operandType(op.count));
    const size = try stride(c, elem);
    const b = c.b;
    const src = try c.operand(op.from);
    const dst = try c.operand(op.to);
    const n = try c.operand(op.count);
    if (size == 0) return;
    const unit: ty.Prim = if (size % 8 == 0) .u64 else if (size % 4 == 0) .u32 else if (size % 2 == 0) .u16 else .u8;
    try transferBytes(c, dst, .prim(unit), try b.mul(n, try b.constU64(size)), .{ .copy = src }, true);
}
pub fn evalCopy(frame: *eval.Frame, op: Copy) !void {
    const src = try frame.pointerOperand(op.from);
    const from = try frame.mem.readPointer(src.address, 8);
    try frame.consume(op.from, src);
    const dst = try frame.pointerOperand(op.to);
    const to = try frame.mem.readPointer(dst.address, 8);
    try frame.consume(op.to, dst);
    const n = try frame.operand(op.count);
    const elem = try copyType(frame.ts, frame.table, src.t, dst.t, n.t);
    const info = try frame.shape(elem);
    const bytes = try std.math.mul(u64, info.size, @intCast(n.bits));
    try frame.charge(bytes);
    try frame.mem.copy(to, from, bytes, info.alignment, true);
}

test "rust.code scaled offsets and zero or one element nonoverlapping copies" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 2, .w1 = 0, .w2 = 0, .w3 = 0 } });
    for ([_]ty.Prim{ .u8, .u16, .u32, .u64 }) |prim| {
        const elem = ty.Ty.prim(prim);
        const ptr = try ts.make(.{ .ptr = .{ .ty = elem, .mutability = .mut } });
        var body = try native.parse(a, "2 u64 u64 u64 bool usize isize u64 u64 u64; 3 lt 1 2; 4 cast 3; 5 cast 3; 6 copy 1; 7 copy 6; 8 copy 2; 7 add 7 5; 0 copy 1; 0 copy 6; ret");
        const locals = try a.dupe(g.LocalInfo, body.locals);
        body.locals = locals;
        for (locals[0..3]) |*l| l.ty = elem;
        locals[6].ty = try ts.make(.{ .array = .{ .elem = elem, .len = len } });
        locals[7].ty = ptr;
        locals[8].ty = ptr;
        const st = try a.dupe(g.Statement, body.statements);
        body.statements = st;
        body.projections = &.{ .{ .constant_index = .{ .min_len = 2, .offset = 0, .from_end = false } }, .deref };
        st[3].assign.value = .{ .repeat = .{ .value = .{ .copy = .of(@fromBackingInt(1)) }, .len = len } };
        for (st[4..6]) |*s| {
            const place = s.assign.value.use.copy;
            s.assign.value = .{ .raw_ref = .{ .mutability = .mut, .place = place } };
        }
        st[4].assign.value.raw_ref.place.path.len = 1;
        st[6].assign.value.binary.op = .offset;
        st[7] = .{ .copy_nonoverlapping = .{ .from = .{ .copy = .of(@fromBackingInt(8)) }, .to = .{ .copy = .of(@fromBackingInt(7)) }, .count = .{ .copy = .of(@fromBackingInt(4)) } } };
        st[8].assign.value.use.copy = .{ .local = @fromBackingInt(7), .path = .{ .start = 1, .len = 1 } };
        try native.runCases(ts, &body, false);
        st[7].copy_nonoverlapping.from = st[7].copy_nonoverlapping.to;
        try std.testing.expectError(error.OverlappingCopy, eval.eval(a, ts, &body, &.{ 1, 2 }));
    }
}
