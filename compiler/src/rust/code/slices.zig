const virtual = @import("virtual.zig");
const std = @import("std");
const interchangeable = @import("../types/relate.zig").interchangeable;
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const lower = @import("lower.zig");
const places = @import("places.zig");
const arrays = @import("arrays.zig");
const records = @import("records.zig");
const floats = @import("floats.zig");
const values = @import("values.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const V = ssa.ValueId;
const C = lower.Context;
const Slot = places.Slot;

/// What a pointer carries beside its address.
pub fn meta(ts: ty.Types, table: ?*const records.Table, whole: ty.Ty) !@import("../layout/mod.zig").Metadata {
    const t = ts.bare(whole);
    const p = switch (ts.get(t)) {
        inline .ptr, .ref => |r| r.ty,
        else => return .none,
    };
    return switch (ts.tag(p)) {
        .prim => if (p == ty.Ty.prim(.str)) .length else .none,
        .slice => .length,
        .dynamic => .vtable,
        .foreign => .foreign,
        // A pattern is on an integer, a character or a pointer, which all have a size.
        .arbitrary_int, .array, .ptr, .ref, .fn_ptr, .fn_def, .pattern => .none,
        .adt, .closure, .coroutine, .coroutine_closure, .tuple => blk: {
            if (p == ty.Ty.unit) break :blk .none;
            const known = table orelse
                return if (ts.tag(p) == .tuple and values.registerTuple(ts, table, p)) .none else error.GapRecordLayout;
            if (known.get(p)) |rec| if (rec.refused == null) break :blk rec.info.metadata;
            // A field's pointee may be known only by the pointer.
            if (known.contains(t)) break :blk (try records.lookup(known, t)).info.metadata;
            if (ts.tag(p) == .tuple and values.registerTuple(ts, table, p)) break :blk .none;
            break :blk (try records.lookup(known, p)).info.metadata;
        },
        else => error.GapMetadata,
    };
}

/// A pointer whose metadata is unknown is not wide here, and `places.thinWith` names the reason.
pub fn fat(ts: ty.Types, table: ?*const records.Table, t: ty.Ty) bool {
    const m = meta(ts, table, t) catch return false;
    return m == .length or m == .vtable;
}

/// Both words of a wide pointer.
pub fn pair(c: *C, op: g.Operand) !lower.Pair {
    switch (op) {
        .copy, .move => |p| {
            const s = try c.slot(p);
            if (fat(c.ts, c.records, s.t)) return s.readPair(c);
        },
        .constant => |k| if (fat(c.ts, c.records, k.ty)) return lower.constants.literalSlice(c, k),
    }
    return error.ExpectedSlicePointer;
}

/// Pointers are ordered by address, then by the word beside it.
pub fn compare(c: *C, op: g.BinaryOp, x: g.Operand, y: g.Operand) !V {
    switch (op) {
        .eq, .ne, .lt, .le, .gt, .ge => {},
        .add,
        .sub,
        .mul,
        .div,
        .rem,
        .bit_xor,
        .bit_or,
        .bit_and,
        .shl,
        .shr,
        .cmp,
        .offset,
        => return error.InvalidPointerComparison,
    }
    var ends: [2]lower.Pair = undefined;
    const wide = fat(c.ts, c.records, try c.operandType(x));
    for ([_]g.Operand{ x, y }, &ends) |v, *end| {
        if (wide != fat(c.ts, c.records, try c.operandType(v))) return error.PointerTypeMismatch;
        const p: lower.Pair = if (wide) try pair(c, v) else .{ .lo = try c.operand(v), .hi = undefined };
        end.* = .{
            .hi = try floats.bits(c.b, p.lo, .u64),
            .lo = if (wide) try floats.bits(c.b, p.hi, .u64) else undefined,
        };
    }
    if (wide) return @import("wide.zig").compare(c.b, op, ends[0], ends[1], false);
    return lower.binary(c.b, .{ .bits = 64 }, op, ends[0].hi, ends[1].hi);
}

/// The type of the word beside the address, as `ptr_metadata` gives it and a raw pointer takes it. The
/// library's `DynMetadata` is one pointer, which an intrinsic's rewrite reaches by a transmute.
pub fn wordType(ts: ty.Types, table: ?*const records.Table, wide: ty.Ty) !ty.Ty {
    return switch (try meta(ts, table, wide)) {
        .length => .usize,
        .vtable => vtableWord(ts),
        .none, .foreign => error.InvalidRawPointer,
    };
}

pub fn vtableWord(ts: ty.Types) !ty.Ty {
    return ts.make(.{ .ptr = .{ .ty = ty.Ty.unit, .mutability = .not } });
}

pub fn metadata(c: *C, dest: ty.Ty, op: g.Operand) !V {
    if (dest != try wordType(c.ts, c.records, try c.operandType(op))) return error.InvalidPointerMetadata;
    return (try pair(c, op)).hi;
}

/// How far back a cast between wide pointers moves the word beside the address. Only objects move it.
fn shift(ts: ty.Types, table: ?*const records.Table, vtables: ?*const virtual.Registry, from: ty.Ty, to: ty.Ty) !u32 {
    const a = try records.tail(ts, table, from);
    const b = try records.tail(ts, table, to);
    if (a == b or (ts.tag(a) != .dynamic and ts.tag(b) != .dynamic)) return 0;
    if (ts.tag(a) != ts.tag(b)) return error.PointerTypeMismatch;
    return (vtables orelse return error.GapVtable).distance(a, b);
}

const Slice = struct { data: V, len: V };

pub fn assign(c: *C, dest: Slot, r: g.Rvalue) !void {
    const b = c.b;
    const pointee = try places.pointee(c.ts, dest.t);
    const parts: Slice = switch (r) {
        .use => |op| blk: {
            if (!try interchangeable(c.ts, try c.operandType(op), dest.t)) return error.PointerTypeMismatch;
            const words = try pair(c, op);
            break :blk .{ .data = words.lo, .len = words.hi };
        },
        .cast => |x| blk: {
            const src = try c.operandType(x.value);
            const from = try places.pointee(c.ts, src);
            const ends: records.Unsized = if (x.kind == .unsize)
                try records.unsized(c.ts, c.records, from, pointee)
            else
                undefined;
            if (x.kind == .unsize and c.ts.tag(ends.to) == .dynamic and c.ts.tag(ends.from) != .dynamic) {
                const t = try virtual.table(c.vtables, ends.from, ends.to);
                break :blk .{
                    .data = try c.operand(x.value),
                    .len = try virtual.address(b, .{ .table = t, .before = 0 }),
                };
            }
            const beside = try meta(c.ts, c.records, src);
            if (x.kind == .unsize and c.ts.tag(ends.from) == .array and c.ts.tag(ends.to) == .slice) {
                const arr = c.ts.get(ends.from).array;
                if (arr.elem != c.ts.get(ends.to).slice.elem) return error.PointerTypeMismatch;
                break :blk .{ .data = try c.operand(x.value), .len = try b.constU64(try arrays.length(c.ts, arr.len)) };
            }
            if (beside == .length or beside == .vtable) {
                const by = try shift(c.ts, c.records, c.vtables, from, pointee);
                const words = try pair(c, x.value);
                break :blk .{
                    .data = words.lo,
                    .len = if (by == 0) words.hi else try b.sub(words.hi, try b.constU64(by)),
                };
            }
            return error.GapSliceCast;
        },
        inline .ref, .raw_ref => |x, tag| blk: {
            const s = try c.slot(x.place);
            if (s.t != pointee or s.derefs == 0) return error.GapSliceBorrow;
            break :blk .{ .data = try places.pointing(c, tag, try s.address(c)), .len = try s.length(c) };
        },
        .aggregate => |ag| blk: {
            if (ag.kind != .raw_ptr or ag.kind.raw_ptr.pointee != pointee or ag.fields.len != 2) {
                return error.InvalidRawPointer;
            }
            const args = try lower.range(g.Operand, c.body.operands, ag.fields);
            const data = try c.operandType(args[0]);
            if (c.ts.tag(data) != .ptr or try c.operandType(args[1]) != try wordType(c.ts, c.records, dest.t)) {
                return error.InvalidRawPointer;
            }
            try places.thinWith(c.ts, data, c.records);
            break :blk .{ .data = try c.operand(args[0]), .len = try c.operand(args[1]) };
        },
        else => return error.GapSliceRvalue,
    };
    try dest.writePair(c, .{ .lo = parts.data, .hi = parts.len });
}

const eval = @import("eval.zig");

pub fn evalCast(self: *eval.Frame, dst: eval.Slot, c: @FieldType(g.Rvalue, "cast")) !void {
    const src = try self.pointerOperand(c.value);
    const ptr = try self.mem.readPointer(src.address, src.by(self.mem.word));
    var len: ?u64 = null;
    if (c.kind == .unsize) {
        const ends = try records.unsized(self.ts, self.table, try self.pointee(src.t), try self.pointee(dst.t));
        const from = ends.from;
        const to = ends.to;
        if (self.ts.tag(to) == .dynamic) {
            const vtable = if (self.ts.tag(from) == .dynamic) held: {
                const by = try shift(self.ts, self.table, self.vtables.registry, from, to);
                break :held try self.vtables.raise(
                    self,
                    try self.mem.readPointer(try self.mem.offset(src.address, self.mem.word), src.by(self.mem.word)),
                    by,
                );
            } else try self.vtables.metadata(self, from, to);
            try self.consume(c.value, src);
            try self.mem.writePointer(dst.address, dst.by(self.mem.word), ptr);
            return self.mem.writePointer(
                try self.mem.offset(dst.address, self.mem.word),
                dst.by(self.mem.word),
                vtable,
            );
        }
        if (self.ts.tag(from) != .array or self.ts.tag(to) != .slice) return error.GapSliceCast;
        const arr = try self.array(from);
        if (arr.elem != self.ts.get(to).slice.elem) return error.InvalidSlice;
        len = arr.len;
    } else if (fat(self.ts, self.table, dst.t)) {
        if (!fat(self.ts, self.table, src.t)) return error.InvalidSlice;
        const by = try shift(
            self.ts,
            self.table,
            self.vtables.registry,
            try self.pointee(src.t),
            try self.pointee(dst.t),
        );
        if (try meta(self.ts, self.table, dst.t) == .vtable) {
            const vtable = try self.vtables.raise(
                self,
                try self.mem.readPointer(try self.mem.offset(src.address, self.mem.word), src.by(self.mem.word)),
                by,
            );
            try self.consume(c.value, src);
            try self.mem.writePointer(dst.address, dst.by(self.mem.word), ptr);
            return self.mem.writePointer(
                try self.mem.offset(dst.address, self.mem.word),
                dst.by(self.mem.word),
                vtable,
            );
        }
        len = @intCast(try self.mem.read(
            try self.mem.offset(src.address, self.mem.word),
            self.mem.word,
            src.by(self.mem.word),
        ));
    }
    try self.consume(c.value, src);
    try self.mem.writePointer(dst.address, dst.by(self.mem.word), ptr);
    if (len) |n| {
        try self.mem.write(try self.mem.offset(dst.address, self.mem.word), self.mem.word, dst.by(self.mem.word), n);
    }
}

pub fn evalMetadata(self: *eval.Frame, dst: eval.Slot, op: g.Operand) !void {
    const src = try self.pointerOperand(op);
    if (!fat(self.ts, self.table, src.t)) return error.GapPointerMetadata;
    if (dst.t != try wordType(self.ts, self.table, src.t)) return error.InvalidPointerMetadata;
    const word = try self.mem.offset(src.address, self.mem.word);
    if (dst.t != ty.Ty.usize) {
        const vtable = try self.mem.readPointer(word, src.by(self.mem.word));
        try self.consume(op, src);
        return self.mem.writePointer(dst.address, dst.by(self.mem.word), vtable);
    }
    const len = try self.mem.read(word, self.mem.word, src.by(self.mem.word));
    try self.consume(op, src);
    try self.write(dst, len);
}

pub fn evalRaw(self: *eval.Frame, dst: eval.Slot, ag: @FieldType(g.Rvalue, "aggregate")) !void {
    if (!fat(self.ts, self.table, dst.t) or ag.kind.raw_ptr.pointee != try self.pointee(dst.t) or ag.fields.len != 2) {
        return error.InvalidRawPointer;
    }
    const args = try lower.range(g.Operand, self.body.operands, ag.fields);
    const src = try self.pointerOperand(args[0]);
    if (self.ts.tag(src.t) != .ptr or fat(self.ts, self.table, src.t)) return error.InvalidRawPointer;
    const data = try self.mem.readPointer(src.address, src.by(self.mem.word));
    try self.consume(args[0], src);
    const word = try wordType(self.ts, self.table, dst.t);
    if (word != ty.Ty.usize) {
        const beside = try self.pointerOperand(args[1]);
        if (beside.t != word) return error.InvalidRawPointer;
        const vtable = try self.mem.readPointer(beside.address, beside.by(self.mem.word));
        try self.consume(args[1], beside);
        try self.mem.writePointer(dst.address, dst.by(self.mem.word), data);
        return self.mem.writePointer(try self.mem.offset(dst.address, self.mem.word), dst.by(self.mem.word), vtable);
    }
    const len = try self.operand(args[1]);
    if (len.t != word) return error.InvalidRawPointer;
    try self.mem.writePointer(dst.address, dst.by(self.mem.word), data);
    try self.mem.write(try self.mem.offset(dst.address, self.mem.word), self.mem.word, dst.by(self.mem.word), len.bits);
}

test "rust.code array unsizing, slice metadata and indexed subslices" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 4, .w1 = 0, .w2 = 0, .w3 = 0 } });
    for ([_]ty.Prim{ .u8, .u16, .u32, .u64 }) |prim| {
        const elem = ty.Ty.prim(prim);
        const arr = try ts.make(.{ .array = .{ .elem = elem, .len = len } });
        const slice = try ts.make(.{ .slice = .{ .elem = elem } });
        const ptr = try ts.make(.{ .ref = .{ .ty = arr, .region = .re_erased, .mutability = .not } });
        const fat_ptr = try ts.make(.{ .ref = .{ .ty = slice, .region = .re_erased, .mutability = .not } });
        var body = try native.parse(
            a,
            "2 usize u64 u64 u64 u64 u64 u64 usize u64 usize u64; 3 copy 1; 3 copy 2; 4 copy 3; 5 copy 4; 6 copy 5; 10 copy 6; 10 copy 5; 7 copy 6; 8 copy 6; 9 cast 8; 0 add 7 9; ret",
        );
        const locals = try a.dupe(g.LocalInfo, body.locals);
        body.locals = locals;
        locals[1].ty = elem;
        locals[2].ty = elem;
        locals[3].ty = arr;
        locals[4].ty = ptr;
        locals[5].ty = fat_ptr;
        locals[6].ty = fat_ptr;
        locals[8].ty = elem;
        locals[10].ty = try ts.make(.{ .ptr = .{ .ty = fat_ptr, .mutability = .mut } });
        const stmts = try a.dupe(g.Statement, body.statements);
        body.statements = stmts;
        body.projections = &.{
            .{ .constant_index = .{ .offset = 2, .min_len = 3, .from_end = false } },
            .deref,
            .{ .subslice = .{ .from = 1, .to = 1, .from_end = true } },
            .deref,
            .{ .constant_index = .{ .offset = 1, .min_len = 1, .from_end = true } },
        };
        stmts[0].assign.value = .{ .repeat = .{ .value = .{ .copy = .of(@fromBackingInt(1)) }, .len = len } };
        stmts[1].assign.place.path.len = 1;
        stmts[2].assign.value = .{ .ref = .{ .kind = .shared, .region = .erased, .place = .of(@fromBackingInt(3)) } };
        stmts[3].assign.value = .{ .cast = .{
            .kind = .unsize,
            .value = .{ .copy = .of(@fromBackingInt(4)) },
            .ty = fat_ptr,
        } };
        stmts[4].assign.value = .{ .ref = .{
            .kind = .shared,
            .region = .erased,
            .place = .{ .local = @fromBackingInt(5), .path = .{ .start = 1, .len = 2 } },
        } };
        stmts[5].assign.value = .{ .raw_ref = .{ .mutability = .mut, .place = .of(@fromBackingInt(6)) } };
        stmts[6].assign.place.path = .{ .start = 1, .len = 1 };
        stmts[7].assign.value = .{ .unary = .{ .op = .ptr_metadata, .value = .{ .copy = stmts[6].assign.place } } };
        stmts[8].assign.value.use.copy.path = .{ .start = 3, .len = 2 };
        stmts[6].assign.value.use.copy.local = @fromBackingInt(6);
        try native.runCases(ts, &body, false);
        stmts[6].assign.value.use.copy.local = @fromBackingInt(5);
        try native.runCases(ts, &body, false);
    }
}
