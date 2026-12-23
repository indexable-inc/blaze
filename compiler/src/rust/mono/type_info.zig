//! The discriminants and payloads of the pinned core reflection ABI.
const std = @import("std");
const ty = @import("../types/ty.zig");
const eval = @import("../code/eval.zig");
const enums = @import("../code/enums.zig");
const records = @import("../code/records.zig");
const Slot = eval.Slot;
const Frame = eval.Frame;

fn field(frame: *Frame, dst: Slot, index: usize, count: usize) !Slot {
    const rec = try records.lookup(frame.table, dst.t);
    if (rec.overlay or rec.enumeration != null or rec.fields.len != count) return error.GapTypeInfo;
    return dst.part(frame.mem, rec.fields[index], rec.info.offsets[index]);
}

fn variant(frame: *Frame, dst: Slot, count: usize, index: u32, payload: bool) !?Slot {
    const e = try enums.get(frame.table, dst.t);
    if (e.count != count or e.variants[index].len != @intFromBool(payload)) return error.GapTypeInfo;
    try enums.evalSet(frame, dst, index);
    if (!payload) return null;
    return try dst.part(frame.mem, e.variants[index][0], e.info.variants[index].offsets[0]);
}

pub fn option(frame: *Frame, dst: Slot, some: bool) !?Slot {
    return variant(frame, dst, 2, @intFromBool(some), some);
}

pub fn size(queue: anytype, frame: *Frame, dst: Slot, t: ty.Term) !void {
    if (try option(frame, dst, try queue.layout.metadata(t) == .none)) |value| {
        if (value.t != ty.Term.prim(.usize)) return error.GapTypeInfo;
        try frame.write(value, (try queue.layout.get(t)).size);
    }
}

pub fn signed(ts: ty.Types, t: ty.Term) !bool {
    const k = ts.get(t);
    if (k == .arbitrary_int) return k.arbitrary_int.value.signed;
    if (k != .prim) return false;
    return switch (k.prim) {
        .i8, .i16, .i32, .i64, .i128, .isize => true,
        .bool, .char, .str, .never, .u8, .u16, .u32, .u64, .u128, .usize, .f16, .f32, .f64, .f128 => false,
    };
}

const Kind = enum(u32) { Tuple, Array, Slice, DynTrait, Struct, Enum, Union, Bool, Char, Int, Float, Str, Reference, Pointer, FnPtr, Other };

fn kindOf(queue: anytype, t: ty.Term) !Kind {
    return switch (queue.ts.get(t)) {
        .prim => |p| switch (p) {
            .bool => .Bool,
            .char => .Char,
            .str => .Str,
            .never => .Other,
            .i8, .i16, .i32, .i64, .i128, .isize, .u8, .u16, .u32, .u64, .u128, .usize => .Int,
            .f16, .f32, .f64, .f128 => .Float,
        },
        .arbitrary_int => .Int,
        .adt => |x| switch ((try queue.q.adt(x.def)).kind) {
            .struct_ => .Struct,
            .enum_ => .Enum,
            .union_ => .Union,
        },
        .tuple => .Tuple,
        .array => .Array,
        .slice => .Slice,
        .dynamic => .DynTrait,
        .ref => .Reference,
        .ptr => .Pointer,
        .fn_ptr => .FnPtr,
        .fn_def, .foreign, .closure, .coroutine, .coroutine_closure, .pattern => .Other,
        .alias, .via, .param, .infer, .placeholder, .err, .re_infer, .re_static, .re_erased, .re_param, .re_bound, .re_placeholder, .ct_param, .ct_int, .ct_tree, .ct_str, .ct_unevaluated, .ct_infer, .list, .sig, .is_trait, .is_projection, .outlives_region, .outlives_ty, .const_has_type, .const_holds, .exists_trait, .exists_projection, .exists_auto => error.GapTypeInfo,
    };
}

pub fn write(queue: anytype, frame: *Frame, dst: Slot, t: ty.Term) !void {
    const kind = try kindOf(queue, t);
    const payload = try variant(frame, try field(frame, dst, 0, 1), @typeInfo(Kind).@"enum".field_names.len, @backingInt(kind), kind == .DynTrait or kind == .Str) orelse return;
    if (kind == .Str) {
        if ((try frame.shape(payload.t)).size != 0) return error.GapTypeInfo;
        return;
    }
    const slice = try field(frame, payload, 0, 1);
    const ts = queue.ts;
    const object = ts.get(t).dynamic;
    const preds = ts.items(object.preds);
    const list = try Sequence.init(queue, frame, slice, preds.len);
    for (preds, 0..) |pred, i| {
        const auto = ts.tag(pred.term()) == .exists_auto;
        if (!auto and ts.tag(pred.term()) != .exists_trait) return error.GapTypeInfo;
        const singleton = try ts.make(.{ .dynamic = .{ .region = .re_erased, .regions = if (auto) 0 else object.regions, .preds = try ts.list(&.{pred}) } });
        const entry = try list.at(frame, i);
        const tr = try field(frame, entry, 0, 1);
        const id = try field(frame, tr, 0, 2);
        const flag = try field(frame, tr, 1, 2);
        const layout = try frame.shape(id.t);
        if (layout.size != 16 or flag.t != ty.Term.bool) return error.GapTypeInfo;
        try frame.mem.write(id.address, 16, layout.alignment, try queue.typeId(singleton));
        try frame.write(flag, @intFromBool(auto));
    }
    try list.finish(frame, slice);
}

const Sequence = struct {
    data: @import("../code/memory.zig").Pointer,
    elem: ty.Term,
    stride: u64,
    len: usize,

    fn init(queue: anytype, frame: *Frame, slice: Slot, len: usize) !Sequence {
        const ts = queue.ts;
        const reference = ts.get(slice.t);
        if (reference != .ref or reference.ref.mutability != .not) return error.GapTypeInfo;
        const sequence = ts.get(reference.ref.ty);
        if (sequence != .slice) return error.GapTypeInfo;
        const elem = sequence.slice.elem;
        try records.remember(&queue.records, queue.a, &queue.layout, elem);
        const shape = try frame.shape(elem);
        const bytes = try std.math.mul(u64, len, shape.size);
        try frame.charge(bytes);
        const data = try frame.mem.alloc(frame.a, bytes, shape.alignment);
        return .{ .data = data, .elem = elem, .stride = shape.size, .len = len };
    }
    fn at(list: Sequence, frame: *Frame, i: usize) !Slot {
        return .{ .address = try frame.mem.offset(list.data, @intCast(i * list.stride)), .t = list.elem };
    }
    fn finish(list: Sequence, frame: *Frame, slice: Slot) !void {
        try frame.mem.freeze(list.data);
        try frame.mem.writePointer(slice.address, slice.by(8), list.data);
        try frame.mem.write(try frame.mem.offset(slice.address, 8), 8, slice.by(8), list.len);
    }
};
