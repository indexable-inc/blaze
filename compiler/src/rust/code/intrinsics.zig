//! The caller resolves intrinsic identities before lowering. Names alone cannot
//! distinguish compiler operations from ordinary functions with the same name.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const g = @import("../flow/graph.zig");
const Ty = ty.Ty;
const ssa = @import("../../ir/ssa/mod.zig");
const C = @import("lower.zig").Context;
const Slot = places.Slot;
const eval = @import("eval.zig");
const wide = @import("wide.zig");
const floats = @import("floats.zig");
const convention = ssa.convention;

pub const atomic = @import("atomic.zig");
const vectors = @import("vectors.zig");
pub const transfer = @import("transfer.zig");
const measure = @import("measure.zig");
pub const heap = @import("heap.zig");
pub const float_calls = @import("float_calls.zig");
const ty = @import("../types/ty.zig");
const places = @import("places.zig");
const arrays = @import("arrays.zig");
const math = std.math;
const Allocator = std.mem.Allocator;
pub const Op = enum {
    va_arg,
    widen_add_pairs,
    byte_sign_mask,
    rotate_left,
    rotate_right,
    caller_location,
    pointer_distance,
    pointer_equal,
    raw_equal,
    square_root,
    volatile_load,
    volatile_store,
    unaligned_volatile_load,
    unaligned_volatile_store,
    value_size,
    value_alignment,
    vtable_size,
    vtable_alignment,
    catch_panic,
};
pub const Reflection = enum {
    info,
    size,
    signed,
    vtable,
    variants,
    variant_name,
    fields,
    field_id,
    actual,
    field_name,
    offset,
    element,
    pointee,
    generics,
    function,
    diagnostic_name,
};
pub const Binding = union(enum) {
    reflection: Reflection,
    simple: Op,
    atomic: atomic.Spec,
    vector: vectors.Op,
    transfer: transfer.Spec,
    barrier: ssa.Barrier.Kind,
    heap: heap.Op,
    float: float_calls.Op,
};
pub const Table = struct {
    entries: IdMap(Ty, Binding) = .empty,
    pub const empty: Table = .{};

    pub fn put(self: *Table, a: Allocator, t: Ty, op: Op) !void {
        try self.entries.put(a, t, .{ .simple = op });
    }

    pub fn putAtomic(self: *Table, a: Allocator, t: Ty, spec: atomic.Spec) !void {
        try self.entries.put(a, t, .{ .atomic = spec });
    }

    pub fn bind(self: *Table, a: Allocator, t: Ty, binding: Binding) !void {
        try self.entries.put(a, t, binding);
    }

    pub fn contains(self: *const Table, t: Ty) bool {
        return self.entries.contains(t);
    }

    pub fn get(self: *const Table, t: Ty) ?Binding {
        return self.entries.get(t);
    }

    /// What generated code does itself. For the rest of them it calls the library's body.
    pub fn native(self: *const Table, t: Ty) ?Binding {
        const found = self.entries.get(t) orelse return null;
        return if (found == .heap or found == .float) null else found;
    }

    pub fn deinit(self: *Table, a: Allocator) void {
        self.entries.deinit(a);
    }
};

fn listSize(row: *const convention.Convention) u32 {
    return switch (row.variadic) {
        .stack, .mirrored => 8,
        .named => 32,
        .vector_count => 24,
    };
}

fn checkList(c: *C, t: Ty, row: *const convention.Convention) !void {
    const info = try @import("values.zig").layoutOf(c.ts, c.records, t);
    if (info.size != listSize(row) or info.alignment != 8) return error.GapVariadicType;
}

pub fn start(c: *C, plan: *const @import("abi.zig").Plan) !void {
    const cursor = (plan.c orelse return error.GapVariadicDefinition).cursor;
    if (plan.convention != .system) return error.GapVariadicDefinition;
    const row = convention.of(cursor.target);
    const b = c.b;
    const offset = std.mem.alignForward(u32, cursor.bytes, 8);
    const incoming = try b.argumentArea(.incoming, try math.add(u32, offset, 8), .system);
    const stack = try b.add(incoming, try b.constU64(offset));
    const list = if (plan.fixed == c.body.args) raw: {
        c.va_list = try b.stackAlloc(listSize(row), 8);
        break :raw c.va_list;
    } else local: {
        const dest = try c.slot(.of(@fromBackingInt(c.body.args)));
        try checkList(c, dest.t, row);
        if (!try @import("values.zig").inMemory(c.ts, c.records, dest.t)) {
            if (listSize(row) != 8) return error.GapVariadicType;
            return c.write(dest.id, try first(c, row, cursor.gp, stack));
        }
        break :local try dest.address(c);
    };
    const gp: u32 = cursor.gp * 8;
    const fp = row.savedGp() + @as(u32, cursor.fp) * 16;
    switch (row.variadic) {
        .stack, .mirrored => try b.store64(list, try first(c, row, cursor.gp, stack), 0),
        .vector_count => {
            const saved = try b.registerSave(cursor.target);
            try b.store32(list, try b.constU64(gp), 0);
            try b.store32(list, try b.constU64(fp), 4);
            try b.store64(list, stack, 8);
            try b.store64(list, saved, 16);
        },
        .named => {
            const saved = try b.registerSave(cursor.target);
            try b.store64(list, stack, 0);
            try b.store64(list, try b.add(saved, try b.constU64(row.savedGp())), 8);
            try b.store64(list, try b.add(saved, try b.constU64(row.saved())), 16);
            try b.store32(list, try b.constU64(gp -% row.savedGp()), 24);
            try b.store32(list, try b.constU64(fp -% row.saved()), 28);
        },
    }
}

// Win64's mirrored GP arguments must be contiguous with the caller's stack arguments.
fn first(c: *C, row: *const convention.Convention, gp: u8, stack: ssa.ValueId) !ssa.ValueId {
    if (!row.positional or gp == row.gp.len) return stack;
    const b = c.b;
    const saved = try b.registerSave(c.target orelse return error.GapCTarget);
    const home = try b.sub(stack, try b.constU64(row.shadow));
    for (gp..row.gp.len) |i| {
        const at: u32 = @intCast(i * 8);
        try b.store64(home, try b.load64(saved, at), at);
    }
    return b.add(home, try b.constU64(gp * 8));
}

pub fn variadicSize(t: Ty) !u8 {
    if (t == Ty.prim(.i32) or t == Ty.prim(.u32)) return 4;
    if (t == Ty.prim(.f64) or t == Ty.prim(.i64) or t == Ty.prim(.u64)) return 8;
    return error.GapVariadicType;
}

fn next(c: *C, dest: Slot, args: []const g.Operand) !void {
    const b = c.b;
    const row = convention.of(c.target orelse return error.GapCTarget);
    const list = if (args.len == 1) ref: {
        const t = try places.pointee(c.ts, try c.operandType(args[0]));
        try checkList(c, t, row);
        break :ref try c.operand(args[0]);
    } else if (args.len == 0 and c.va_list != ssa.NONE) c.va_list else return error.CallArity;
    const fp = dest.t == Ty.prim(.f64);
    const small = if (c.ts.tag(dest.t) == .ptr) ptr: {
        try places.thinWith(c.ts, dest.t, c.records);
        break :ptr false;
    } else try variadicSize(dest.t) == 4;
    const overflow: u32 = if (row.variadic == .vector_count) 8 else 0;
    const stack = try b.load64(list, overflow);
    const after = try b.add(stack, try b.constU64(8));
    const ptr = switch (row.variadic) {
        .stack, .mirrored => blk: {
            try b.store64(list, after, overflow);
            break :blk stack;
        },
        .named, .vector_count => blk: {
            // AAPCS offsets count up from negative values to zero, SysV from zero to the bank limit.
            const arm = row.variadic == .named;
            const field: u32 = (if (arm) @as(u32, 24) else 0) + (if (fp) @as(u32, 4) else 0);
            const base = try b.load64(list, if (arm and !fp) 8 else 16);
            const offset = try b.load32(list, field);
            const limit = if (fp) row.saved() else row.savedGp();
            const fits = if (arm)
                try b.cmp(.cmp_ult, try b.constU64(0x7fffffff), offset)
            else
                try b.cmp(.cmp_ult, offset, try b.constU64(limit));
            const reg = try b.add(base, if (arm) try b.sub(offset, try b.constU64(1 << 32)) else offset);
            const advance = try b.add(offset, try b.constU64(if (fp) 16 else 8));
            try b.store32(list, try b.select(.u64, fits, advance, offset), field);
            try b.store64(list, try b.select(.u64, fits, stack, after), overflow);
            break :blk try b.select(.u64, fits, reg, stack);
        },
    };
    const v = if (small) try b.load32(ptr, 0) else try b.load64(ptr, 0);
    try dest.put(c, if (fp) try floats.bits(b, v, .f64) else v);
}

fn rotation(result: Ty, x: Ty, n: Ty) !void {
    if (result != x or (x != Ty.prim(.u128) and x != Ty.prim(.i128)) or n != Ty.prim(.u32)) {
        return error.InvalidRotation;
    }
}

/// The instruction holds its operand, so the operand must be a constant.
fn barrier(c: *C, kind: ssa.Barrier.Kind, args: []const g.Operand) !void {
    const options = ssa.Barrier.options(kind);
    if (args.len != @intFromBool(options != 0)) return error.CallArity;
    if (options == 0) return c.b.barrier(.{ .kind = kind });
    // A named constant reaches the call through a local.
    const n = c.b.constantOf(try c.operand(args[0])) orelse return error.GapBarrierOption;
    if (n >= options) return error.GapBarrierOption;
    try c.b.barrier(.{ .kind = kind, .option = @intCast(n) });
}

pub fn emit(c: *C, binding: Binding, dest: Slot, args: []const g.Operand) !void {
    if (binding == .atomic) return atomic.emit(c, binding.atomic, dest, args);
    if (binding == .vector) return vectors.emit(c, binding.vector, dest, args);
    if (binding == .transfer) return transfer.emit(c, binding.transfer, args);
    if (binding == .barrier) return barrier(c, binding.barrier, args);
    if (binding == .heap or binding == .float or binding == .reflection) return error.InvalidIntrinsic;
    const op = binding.simple;
    switch (op) {
        .caller_location => {
            if (args.len != 0) return error.CallArity;
            if (!places.pointer(c.ts, dest.t)) return error.InvalidCallerLocation;
            try dest.put(c, try c.callerLocation());
        },
        .widen_add_pairs, .byte_sign_mask => try lanes(c, op, dest, args),
        .pointer_distance => {
            if (args.len != 2) return error.CallArity;
            const elem = try counted(c.ts, c.records, dest.t, try c.operandType(args[0]), try c.operandType(args[1]));
            const size = (try @import("values.zig").layoutOf(c.ts, c.records, elem)).size;
            const b = c.b;
            const bytes = try b.sub(try c.operand(args[0]), try c.operand(args[1]));
            const signed = dest.t == Ty.prim(.isize);
            // The library asserts that an element has a size before it comes here.
            const n = if (size == 0) try b.constU64(0) else if (math.isPowerOfTwo(size)) blk: {
                const by = try b.constU64(@ctz(size));
                break :blk if (signed) try b.asr(bytes, by) else try b.lsr(bytes, by);
            } else if (signed) try b.sdiv(bytes, try b.constU64(size)) else try b.udiv(bytes, try b.constU64(size));
            try dest.put(c, try (try @import("lower.zig").Integer.of(c.ts, dest.t)).narrow(b, n));
        },
        .pointer_equal => {
            if (args.len != 2) return error.CallArity;
            try guaranteed(c.ts, c.records, dest.t, try c.operandType(args[0]), try c.operandType(args[1]));
            try dest.put(c, try c.b.cmp(.cmp_eq, try c.operand(args[0]), try c.operand(args[1])));
        },
        .raw_equal => {
            if (args.len != 2) return error.CallArity;
            const elem = try compared(
                c.ts,
                c.records,
                dest.t,
                args.len,
                try c.operandType(args[0]),
                try c.operandType(args[1]),
            );
            const size = (try @import("values.zig").layoutOf(c.ts, c.records, elem)).size;
            try dest.put(c, try arrays.equalBytes(c, try c.operand(args[0]), try c.operand(args[1]), size));
        },
        .square_root => {
            if (args.len != 1) return error.CallArity;
            if (dest.t != try c.operandType(args[0]) or dest.t != Ty.prim(.f32) and dest.t != Ty.prim(.f64)) {
                return error.InvalidIntrinsic;
            }
            try dest.put(c, try c.b.fsqrt(try c.operand(args[0])));
        },
        .volatile_load, .volatile_store, .unaligned_volatile_load, .unaligned_volatile_store => {
            const values = @import("values.zig");
            if (args.len == 0) return error.CallArity;
            const elem = try accessed(
                c.ts,
                c.records,
                op,
                dest.t,
                args.len,
                try c.operandType(args[0]),
                if (args.len == 2) try c.operandType(args[1]) else dest.t,
            );
            const ptr = try c.operand(args[0]);
            const aligned = op == .volatile_load or op == .volatile_store;
            if (loads(op)) {
                try values.readVolatile(c, dest, ptr, aligned);
            } else {
                try values.writeVolatile(c, elem, ptr, args[1], aligned);
            }
        },
        .catch_panic => try @import("unwind.zig").catching(c, dest, args),
        .value_size => try measure.emit(c, .size, dest, args),
        .value_alignment => try measure.emit(c, .alignment, dest, args),
        .vtable_size, .vtable_alignment => try measure.emitTable(
            c,
            if (op == .vtable_size) .size else .alignment,
            dest,
            args,
        ),
        .va_arg => try next(c, dest, args),
        .rotate_left, .rotate_right => {
            if (args.len != 2) return error.CallArity;
            try rotation(dest.t, try c.operandType(args[0]), try c.operandType(args[1]));
            const x = try c.pair(args[0]);
            const n = try c.operand(args[1]);
            const b = c.b;
            const a = try wide.shiftPair(b, x, n, op == .rotate_right, false);
            const d = try wide.shiftPair(b, x, try b.sub(try b.constU64(0), n), op == .rotate_left, false);
            try dest.writePair(c, .{ .lo = try b.bitOr(a.lo, d.lo), .hi = try b.bitOr(a.hi, d.hi) });
        },
    }
}

/// The element that the distance of two pointers counts.
fn counted(ts: ty.Types, records: ?*const @import("records.zig").Table, result: Ty, x: Ty, y: Ty) !Ty {
    if (x != y or (result != Ty.prim(.isize) and result != Ty.prim(.usize))) return error.PointerTypeMismatch;
    return arrays.element(ts, records, x);
}

/// The answer about two addresses is a byte: they differ, they are the same, or only the program can say.
fn guaranteed(ts: ty.Types, records: ?*const @import("records.zig").Table, result: Ty, x: Ty, y: Ty) !void {
    if (x != y or result != Ty.prim(.u8) or @import("slices.zig").fat(ts, records, x)) return error.PointerTypeMismatch;
}

/// The type whose bytes two references compare.
fn compared(ts: ty.Types, records: ?*const @import("records.zig").Table, result: Ty, count: usize, x: Ty, y: Ty) !Ty {
    if (count != 2) return error.CallArity;
    if (ts.tag(x) != .ref or ts.tag(y) != .ref or result != Ty.bool) return error.PointerTypeMismatch;
    const elem = ts.get(x).ref.ty;
    // The two lifetimes can differ. The references cannot be to values of an unknown size.
    if (elem != ts.get(y).ref.ty or @import("slices.zig").fat(ts, records, x)) return error.PointerTypeMismatch;
    return elem;
}

fn loads(op: Op) bool {
    return op == .volatile_load or op == .unaligned_volatile_load;
}

fn accessed(
    ts: ty.Types,
    records: ?*const @import("records.zig").Table,
    op: Op,
    result: Ty,
    count: usize,
    pointer: Ty,
    value: ?Ty,
) !Ty {
    if (count != @as(usize, if (loads(op)) 1 else 2)) return error.CallArity;
    const elem = try arrays.element(ts, records, pointer);
    if ((value orelse elem) != elem or (!loads(op) and (result != Ty.unit or ts.get(pointer).ptr.mutability != .mut))) {
        return error.PointerTypeMismatch;
    }
    return elem;
}

pub fn evaluate(f: *eval.Frame, binding: Binding, dest: eval.Slot, args: []const g.Operand) !void {
    if (binding == .reflection) {
        const host = f.source orelse return error.NonConstCall;
        const reflect = host.reflect orelse return error.GapTypeInfo;
        return reflect(host.context, f, binding.reflection, dest, args);
    }
    if (binding == .atomic) return atomic.evaluate(f, binding.atomic, dest, args);
    // A body for the evaluator has its lanes spelled out.
    if (binding == .vector) return error.InvalidVectorEvaluation;
    if (binding == .transfer) return transfer.evaluate(f, binding.transfer, args);
    if (binding == .barrier) return error.GapVendorIntrinsic;
    if (binding == .heap) return heap.evaluate(f, binding.heap, dest, args);
    if (binding == .float) return float_calls.evaluate(f, binding.float, dest, args);
    const op = binding.simple;
    switch (op) {
        .caller_location => {
            if (args.len != 0) return error.CallArity;
            if (!places.pointer(f.ts, dest.t)) return error.InvalidCallerLocation;
            try f.callerLocation(dest);
        },
        .catch_panic, .square_root => return error.NonConstCall,
        .widen_add_pairs, .byte_sign_mask => try evalLanes(f, op, dest, args),
        .pointer_distance => {
            if (args.len != 2) return error.CallArity;
            const x = try f.pointerOperand(args[0]);
            const y = try f.pointerOperand(args[1]);
            const size = (try f.shape(try counted(f.ts, f.table, dest.t, x.t, y.t))).size;
            const p = try f.mem.readPointer(x.address, x.by(f.mem.word));
            const q = try f.mem.readPointer(y.address, y.by(f.mem.word));
            if (p.id != q.id or (p.id == 0 and p.offset != q.offset)) return error.UnrelatedPointers;
            const bytes = @as(i128, p.offset) - q.offset;
            if (size == 0 or @rem(bytes, size) != 0 or (bytes < 0 and dest.t == Ty.prim(.usize))) {
                return error.InvalidPointerDistance;
            }
            const n = math.cast(i64, @divExact(bytes, size)) orelse return error.InvalidPointerDistance;
            try f.write(dest, @as(u64, @bitCast(n)));
        },
        .pointer_equal => {
            if (args.len != 2) return error.CallArity;
            const x = try f.pointerOperand(args[0]);
            const y = try f.pointerOperand(args[1]);
            try guaranteed(f.ts, f.table, dest.t, x.t, y.t);
            const known = f.mem.same(
                try f.mem.readPointer(x.address, x.by(f.mem.word)),
                try f.mem.readPointer(y.address, y.by(f.mem.word)),
            );
            try f.write(dest, if (known) |same| @intFromBool(same) else 2);
        },
        .raw_equal => {
            if (args.len != 2) return error.CallArity;
            const x = try f.pointerOperand(args[0]);
            const y = try f.pointerOperand(args[1]);
            const info = try f.shape(try compared(f.ts, f.table, dest.t, args.len, x.t, y.t));
            const p = try f.mem.readPointer(x.address, f.mem.word);
            const q = try f.mem.readPointer(y.address, f.mem.word);
            try f.charge(info.size);
            var same = true;
            var at: u64 = 0;
            // No early end: a later byte without a value, or part of a pointer, is still an error.
            while (at < info.size) {
                const unit: u8 = @intCast(@min(16, info.size - at));
                if (try f.mem.read(
                    try f.mem.offset(p, @intCast(at)),
                    unit,
                    1,
                ) != try f.mem.read(try f.mem.offset(q, @intCast(at)), unit, 1)) {
                    same = false;
                }
                at += unit;
            }
            try f.write(dest, @intFromBool(same));
        },
        .volatile_load, .volatile_store, .unaligned_volatile_load, .unaligned_volatile_store => {
            if (args.len == 0) return error.CallArity;
            const x = try f.pointerOperand(args[0]);
            // An assignment checks the type of a stored value.
            const elem = try accessed(f.ts, f.table, op, dest.t, args.len, x.t, if (loads(op)) dest.t else null);
            const at = try f.mem.readPointer(x.address, x.by(f.mem.word));
            try f.consume(args[0], x);
            const info = try f.shape(elem);
            const alignment = if (op == .volatile_load or op == .volatile_store) info.alignment else 1;
            try info.readable();
            try f.charge(info.size);
            if (loads(op)) return f.mem.copy(dest.address, at, info.size, dest.by(alignment), false);
            const value: eval.Slot = .{ .address = try f.mem.alloc(f.a, info.size, info.alignment), .t = elem };
            try f.assign(value, .{ .use = args[1] });
            try f.mem.copy(at, value.address, info.size, alignment, false);
            try f.mem.free(value.address);
        },
        .value_size => try measure.evaluate(f, .size, dest, args),
        .value_alignment => try measure.evaluate(f, .alignment, dest, args),
        .vtable_size, .vtable_alignment => try measure.evaluateTable(
            f,
            if (op == .vtable_size) .size else .alignment,
            dest,
            args,
        ),
        .va_arg => {
            if (args.len != 0) return error.CallArity;
            const values = f.varargs orelse return error.MissingVariadicFrame;
            if (values.len == 0) return error.VariadicExhausted;
            if (values[0].t != dest.t) return error.VariadicTypeMismatch;
            _ = try variadicSize(dest.t);
            try f.write(dest, values[0].bits);
            f.varargs = values[1..];
        },
        .rotate_left, .rotate_right => {
            if (args.len != 2) return error.CallArity;
            const x = try f.operand(args[0]);
            const n = try f.operand(args[1]);
            try rotation(dest.t, x.t, n.t);
            const shift: u7 = @truncate(n.bits);
            try f.write(
                dest,
                if (op == .rotate_left) math.rotl(u128, x.bits, shift) else math.rotr(u128, x.bits, shift),
            );
        },
    }
}

fn source(args: []const g.Operand) !g.Place {
    if (args.len != 1) return error.CallArity;
    return switch (args[0]) {
        .copy, .move => |p| p,
        .constant => error.GapVectorConstant,
    };
}

fn checkLanes(ts: ty.Types, op: Op, input: Ty, result: Ty) !void {
    const length = arrays.length;
    if (ts.tag(input) != .array) return error.InvalidLaneType;
    const arr = ts.get(input).array;
    if (arr.elem != Ty.prim(.u8)) return error.InvalidLaneType;
    const n = try length(ts, arr.len);
    if (op == .byte_sign_mask) {
        if (n != 32 or result != Ty.prim(.u32)) return error.InvalidLaneType;
    } else {
        if (n != 16 or ts.tag(result) != .array) return error.InvalidLaneType;
        const out = ts.get(result).array;
        if (out.elem != Ty.prim(.u16) or try length(ts, out.len) != 8) return error.InvalidLaneType;
    }
}

fn lanes(c: *C, op: Op, dest: Slot, args: []const g.Operand) !void {
    const src = try c.slot(try source(args));
    try checkLanes(c.ts, op, src.t, dest.t);
    const p = try src.address(c);
    const b = c.b;
    if (op == .widen_add_pairs) {
        try b.store128(try dest.address(c), try b.v128(.vpaddl_u8x16, try b.load128(.u8x16, p, 0), ssa.NONE), 0);
    } else {
        const shift = try b.constU64(16);
        const lo = try b.v128(.vmask_u8x16, try b.load128(.u8x16, p, 0), ssa.NONE);
        const hi = try b.v128(.vmask_u8x16, try b.load128(.u8x16, p, 16), ssa.NONE);
        try dest.put(c, try b.bitOr(lo, try b.shl(hi, shift)));
    }
}

fn evalLanes(f: *eval.Frame, op: Op, dest: eval.Slot, args: []const g.Operand) !void {
    const src = try f.place(try source(args));
    try checkLanes(f.ts, op, src.t, dest.t);
    var bytes: [32]u8 = undefined;
    const n: usize = if (op == .widen_add_pairs) 16 else 32;
    for (bytes[0..n], 0..) |*v, i| v.* = @intCast(try f.mem.read(try f.mem.offset(src.address, @intCast(i)), 1, 1));
    try f.consume(args[0], src);
    if (op == .widen_add_pairs) {
        for (0..8) |i| {
            try f.mem.write(
                try f.mem.offset(dest.address, @intCast(i * 2)),
                2,
                dest.by(2),
                @as(u16, bytes[2 * i]) + bytes[2 * i + 1],
            );
        }
    } else {
        var result: u32 = 0;
        for (bytes, 0..) |byte, i| result |= @as(u32, byte >> 7) << @intCast(i);
        try f.write(dest, result);
    }
}
