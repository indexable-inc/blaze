//! The discriminants and payloads of the pinned core reflection ABI.
const std = @import("std");
const ty = @import("../types/ty.zig");
const eval = @import("../code/eval.zig");
const enums = @import("../code/enums.zig");
const records = @import("../code/records.zig");
const Slot = eval.Slot;
const Frame = eval.Frame;
const ids = @import("../ids.zig");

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

const Kind = enum(u32) {
    Tuple,
    Array,
    Slice,
    DynTrait,
    Struct,
    Enum,
    Union,
    Bool,
    Char,
    Int,
    Float,
    Str,
    Reference,
    Pointer,
    FnPtr,
    Other,
};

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
        .alias,
        .param,
        .infer,
        .placeholder,
        .err,
        .re_infer,
        .re_static,
        .re_erased,
        .re_param,
        .re_bound,
        .re_placeholder,
        .ct_param,
        .ct_int,
        .ct_tree,
        .ct_str,
        .ct_unevaluated,
        .ct_infer,
        .list,
        .sig,
        .is_trait,
        .is_projection,
        .outlives_region,
        .outlives_ty,
        .const_has_type,
        .each_field,
        .const_holds,
        .exists_trait,
        .exists_projection,
        .exists_auto,
        => error.GapTypeInfo,
    };
}

pub fn write(queue: anytype, frame: *Frame, dst: Slot, t: ty.Term) !void {
    const kind = try kindOf(queue, t);
    const payload = try variant(
        frame,
        try field(frame, dst, 0, 1),
        @typeInfo(Kind).@"enum".field_names.len,
        @backingInt(kind),
        kind == .DynTrait or kind == .Str,
    ) orelse return;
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
        const singleton = try ts.make(.{ .dynamic = .{
            .region = .re_erased,
            .regions = if (auto) 0 else object.regions,
            .preds = try ts.list(&.{pred}),
        } });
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
        try frame.mem.writePointer(slice.address, slice.by(frame.mem.word), list.data);
        try frame.mem.write(
            try frame.mem.offset(slice.address, frame.mem.word),
            frame.mem.word,
            slice.by(frame.mem.word),
            list.len,
        );
    }
};

const members = @import("../types/members.zig");
const Operand = @import("../flow/graph.zig").Operand;
const Reflection = @import("../code/intrinsics.zig").Reflection;

fn readIndex(frame: *Frame, arg: Operand) !u32 {
    const value = try frame.operand(arg);
    if (value.t != ty.Term.prim(.usize)) return error.InvalidIntrinsic;
    return std.math.cast(u32, value.bits) orelse error.ReflectionIndex;
}

fn usizeResult(frame: *Frame, dst: Slot, n: u64) !void {
    if (dst.t != ty.Term.prim(.usize)) return error.InvalidIntrinsic;
    try frame.write(dst, n);
}

fn identity(queue: anytype, frame: *Frame, dst: Slot, t: ty.Term) !void {
    const shape = try frame.shape(dst.t);
    if (shape.size != 16) return error.InvalidIntrinsic;
    try frame.mem.write(dst.address, 16, dst.by(shape.alignment), try queue.typeId(t));
}

fn string(frame: *Frame, dst: Slot, text: []const u8) !void {
    const k = frame.ts.get(dst.t);
    if (k != .ref or k.ref.mutability != .not or k.ref.ty != ty.Term.prim(.str)) return error.InvalidIntrinsic;
    try frame.charge(text.len);
    const data = try frame.mem.immutable(frame.a, text, 1);
    try frame.mem.writePointer(dst.address, dst.by(frame.mem.word), data);
    try frame.mem.write(
        try frame.mem.offset(dst.address, frame.mem.word),
        frame.mem.word,
        dst.by(frame.mem.word),
        text.len,
    );
}

pub fn diagnosticName(queue: anytype, frame: *Frame, dst: Slot, t: ty.Term) !void {
    const Recorded = struct {
        q: @TypeOf(queue.q),

        pub fn text(s: @This(), sym: ids.Symbol) []const u8 {
            return s.q.text(sym);
        }

        pub fn name(s: @This(), d: Def) ids.Symbol {
            s.q.read(d, .shell);
            return s.q.name(d);
        }

        pub fn parent(s: @This(), d: Def) ?Def {
            s.q.read(d, .shell);
            return s.q.parent(d);
        }

        pub fn kind(s: @This(), d: Def) @TypeOf(s.q.kind(d)) {
            return s.q.kind(d);
        }
    };
    var text: std.Io.Writer.Allocating = .init(queue.scratch);
    @import("../types/show.zig").write(&text.writer, queue.ts, Recorded{ .q = queue.q }, t) catch
        return error.OutOfMemory;
    try string(frame, dst, text.written());
}

fn coordinate(ts: ty.Types, arg: ty.Arg) !u32 {
    if (arg.sort != .const_) return error.InvalidIntrinsic;
    const k = ts.get(arg.term());
    if (k != .ct_int or k.ct_int.ty != ty.Term.prim(.u32) or k.ct_int.w1 | k.ct_int.w2 | k.ct_int.w3 != 0) {
        return error.InvalidIntrinsic;
    }
    return k.ct_int.w0;
}

pub fn member(queue: anytype, frame: *Frame, dst: Slot, t: ty.Term, op: Reflection, args: []const Operand) !void {
    const ts = queue.ts;
    const q = queue.q;
    var base = t;
    var v: u32 = 0;
    var i: u32 = 0;
    if (op == .actual or op == .field_name or op == .offset) {
        const key = ts.get(t);
        if (key != .adt or key.adt.def != q.lang(.field_representing_type)) return error.InvalidIntrinsic;
        const parts = ts.items(key.adt.args);
        if (parts.len != 3 or parts[0].sort != .ty) return error.InvalidIntrinsic;
        base = parts[0].term();
        v = try coordinate(ts, parts[1]);
        i = try coordinate(ts, parts[2]);
    } else if (op != .variants) {
        v = try readIndex(frame, args[0]);
        if (op == .field_id) i = try readIndex(frame, args[1]);
    }
    const k = ts.get(base);
    const adt = if (k == .adt) try q.adt(k.adt.def) else null;
    if (op == .variants) return usizeResult(frame, dst, if (adt) |a| a.variants.len else @intFromBool(k == .tuple));
    const fields: members.Members = if (adt) |a| blk: {
        if (v >= a.variants.len) return error.ReflectionIndex;
        const chosen = a.variants[v];
        if (op == .variant_name) {
            if (a.kind != .enum_) return error.ReflectionIndex;
            q.read(chosen.def, .shell);
            return string(frame, dst, q.text(q.name(chosen.def)));
        }
        break :blk .{
            .container = base,
            .kind = .{ .fields = .{ .defs = chosen.fields, .args = k.adt.args, .variant = null } },
        };
    } else blk: {
        if (v != 0 or op == .variant_name) return error.ReflectionIndex;
        if (k != .tuple) {
            if (op == .fields) return usizeResult(frame, dst, 0);
            return error.ReflectionIndex;
        }
        break :blk .{ .container = base, .kind = .{ .tuple = k.tuple.elems } };
    };
    if (op == .fields) return usizeResult(frame, dst, fields.count(ts));
    if (i >= fields.count(ts)) return error.ReflectionIndex;
    switch (op) {
        .field_id => try identity(queue, frame, dst, try members.fieldKey(ts, q, base, v, i)),
        .field_name => {
            if (fields.kind == .fields) q.read(fields.kind.fields.defs[i], .shell);
            try string(frame, dst, q.text(try fields.name(q, i)));
        },
        .offset => try usizeResult(frame, dst, try @import("intrinsics.zig").fieldStart(ts, queue, base, v, i)),
        .actual => {
            const actual = switch (fields.kind) {
                .tuple => |elems| ts.items(elems)[i].term(),
                .fields => |s| try queue.normalized(try q.typeOf(s.defs[i]), s.args),
                .variants => unreachable,
            };
            try identity(queue, frame, dst, actual);
        },
        .variants,
        .variant_name,
        .fields,
        .info,
        .size,
        .signed,
        .vtable,
        .element,
        .pointee,
        .generics,
        .function,
        .diagnostic_name,
        => unreachable,
    }
}

pub fn indirect(queue: anytype, frame: *Frame, dst: Slot, t: ty.Term, element: bool) !void {
    const k = queue.ts.get(t);
    const inner: ?ty.Term = if (element)
        (if (k == .array) k.array.elem else if (k == .slice) k.slice.elem else null)
    else
        (if (k == .ref) k.ref.ty else if (k == .ptr) k.ptr.ty else null);
    if (try option(frame, dst, inner != null)) |payload| try identity(queue, frame, payload, inner.?);
}

pub fn generics(queue: anytype, frame: *Frame, dst: Slot, t: ty.Term) !void {
    const ts = queue.ts;
    const k = ts.get(t);
    const args = ts.items(if (k == .adt)
        k.adt.args
    else if (k == .fn_def)
        k.fn_def.args
    else if (k == .closure)
        k.closure.args
    else if (k == .coroutine)
        k.coroutine.args
    else if (k == .coroutine_closure)
        k.coroutine_closure.args
    else
        ty.Term.no_args);
    const list = try Sequence.init(queue, frame, dst, args.len);
    for (args, 0..) |arg, i| {
        const tag: u32 = switch (arg.sort) {
            .region => 0,
            .ty => 1,
            .const_ => 2,
        };
        const payload = try variant(frame, try list.at(frame, i), 3, tag, true) orelse return error.GapTypeInfo;
        if (arg.sort == .region) {
            if ((try frame.shape(payload.t)).size != 0) return error.GapTypeInfo;
            continue;
        }
        var actual = arg.term();
        if (arg.sort == .const_) {
            const value = ts.get(actual);
            actual = if (value == .ct_int)
                value.ct_int.ty
            else if (value == .ct_tree)
                value.ct_tree.ty
            else if (value == .ct_str)
                ty.Term.prim(.str)
            else
                return error.GapTypeInfo;
        }
        try identity(queue, frame, try field(frame, payload, 0, 1), actual);
    }
    try list.finish(frame, dst);
}

pub fn function(queue: anytype, frame: *Frame, dst: Slot, t: ty.Term) !void {
    const ts = queue.ts;
    const k = ts.get(t);
    const ptr = try option(frame, dst, k == .fn_ptr) orelse return;
    const sig = ts.get(k.fn_ptr.sig).sig;
    // An input alone cannot name a lifetime bound by the whole signature.
    if (ts.flags(sig.tys).outer != 0) return error.GapBoundFunctionReflection;
    const all = ts.items(sig.tys);
    if (all.len == 0) return error.GapTypeInfo;
    const inputs = all[0 .. all.len - 1];
    try frame.write(try field(frame, ptr, 0, 7), @intFromBool(sig.flags.is_unsafe));
    const abi = try field(frame, ptr, 1, 7);
    const name = queue.q.text(sig.abi);
    const tag: u32 = if (sig.abi == .empty or std.mem.eql(u8, name, "Rust"))
        1
    else if (std.mem.eql(u8, name, "C"))
        2
    else
        0;
    if (try variant(frame, abi, 3, tag, tag == 0)) |s| try string(frame, s, name);
    const slice = try field(frame, ptr, 2, 7);
    const list = try Sequence.init(queue, frame, slice, inputs.len);
    for (inputs, 0..) |input, i| try identity(queue, frame, try list.at(frame, i), input.term());
    try list.finish(frame, slice);
    try identity(queue, frame, try field(frame, ptr, 3, 7), all[inputs.len].term());
    try frame.write(try field(frame, ptr, 4, 7), @intFromBool(sig.flags.variadic));
    // Fn pointer signatures carry no splat in the front end.
    try frame.write(try field(frame, ptr, 5, 7), 0);
    try frame.write(try field(frame, ptr, 6, 7), 0);
}

const DescError = @import("../types/query.zig").Error;
const Def = ids.Def;
const lower = @import("../items/lower.zig");

fn descriptionParts(ts: ty.Types, value: ty.Term) ?[]const ty.Arg {
    const tree = ts.get(value);
    if (tree != .ct_tree) return null;
    return ts.items(tree.ct_tree.fields);
}

fn only(ts: ty.Types, value: ty.Term) ?ty.Term {
    const row = descriptionParts(ts, value) orelse return null;
    return if (row.len == 1) row[0].term() else null;
}

fn textOf(q: anytype, d: Def, value: ty.Term) DescError![]const u8 {
    const bytes = descriptionParts(
        q.types,
        only(q.types, value) orelse return q.fail(d, "expected a string reference"),
    ) orelse return q.fail(d, "expected a string");
    const buf = try q.a.alloc(u8, bytes.len);
    defer q.a.free(buf);
    for (bytes, buf) |byte, *out| {
        const n = q.types.get(byte.term());
        if (n != .ct_int or n.ct_int.ty != ty.Term.prim(.u8)) return q.fail(d, "expected string bytes");
        out.* = @truncate(n.ct_int.w0);
    }
    return q.text(try q.symbol(buf));
}

/// Decode the reflection ABI only after ordinary constant evaluation. The
/// tree already bounds the number and depth of recursive calls.
pub fn describe(queue: anytype, d: Def, value: ty.Term, path: []const u8) DescError!ty.Term {
    const q = queue.q;
    const ts = queue.ts;
    const row = descriptionParts(ts, value) orelse return q.fail(d, "expected TypeDesc");
    if (row.len != 2) return q.fail(d, "expected a type description variant");
    const tag = ts.get(row[0].term());
    if (tag != .ct_int) return q.fail(d, "invalid type description tag");
    const payload = row[1].term();
    if (tag.ct_int.w0 == 2) {
        const msg = try std.fmt.allocPrint(q.a, "E0080 {s}{s}", .{ path, try textOf(q, d, payload) });
        defer q.a.free(msg);
        return q.fail(d, msg);
    }
    const inner = only(ts, payload) orelse return q.fail(d, "invalid type description payload");
    if (tag.ct_int.w0 == 0) {
        const key = ts.get(inner);
        if (key != .ct_int or key.ct_int.ty != ty.Term.prim(.u128)) {
            return q.fail(d, "expected a reflected type identity");
        }
        const n = key.ct_int;
        const id = n.w0 | (@as(u128, n.w1) << 32) | (@as(u128, n.w2) << 64) | (@as(u128, n.w3) << 96);
        return queue.type_ids.get(id) orelse q.fail(d, "unknown reflected type identity");
    }
    if (tag.ct_int.w0 != 1) return q.fail(d, "invalid type description variant");
    const fields = descriptionParts(ts, inner) orelse return q.fail(d, "expected a slice of fields");
    const columns = try q.a.alloc(lower.Column, fields.len);
    defer q.a.free(columns);
    for (fields, columns, 0..) |item, *column, i| {
        const pair = descriptionParts(ts, item.term()) orelse return q.fail(d, "expected a field description");
        if (pair.len != 2) return q.fail(d, "expected a field name and type");
        const name = try textOf(q, d, pair[0].term());
        var lexed = try @import("../syntax/lexer.zig").lex(q.a, name);
        defer lexed.deinit(q.a);
        if (lexed.tokens.len != 2 or
            !lexed.tokens.items(.tag)[0].isIdentLike() or
            lexed.tokens.items(.len)[0] != name.len)
        {
            const msg = try std.fmt.allocPrint(q.a, "E0080 {s}Record[{d}].name: invalid field `{s}`", .{
                path,
                i,
                name,
            });
            defer q.a.free(msg);
            return q.fail(d, msg);
        }
        const child = try std.fmt.allocPrint(q.a, "{s}Record[{d}].ty.", .{ path, i });
        defer q.a.free(child);
        column.* = .{ .name = name, .index = i, .value = try describe(queue, d, pair[1].term(), child) };
    }
    return lower.recordType(q, d, columns, path);
}
