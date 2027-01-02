//! Pass the same slices as an explicit derive to the formatter's helpers.
const g = @import("../flow/graph.zig");
const ids = @import("../ids.zig");
const derive = @import("../names/builtin/derive.zig");
const ty = @import("../types/ty.zig");
const numbers = @import("../types/numbers.zig");
const T = ty.Ty;

fn shared(ts: ty.Types, t: T) !T {
    return ts.make(.{ .ref = .{ .ty = t, .mutability = .not, .region = .re_erased } });
}

fn name(t: T, text: ids.Symbol) g.Operand {
    return .{ .constant = .{ .ty = t, .value = .{ .bytes = .{ .kind = .str, .text = text } } } };
}

fn borrow(b: anytype, ts: ty.Types, local: g.Local) !g.Local {
    const ref = try b.local(try shared(ts, b.locals.items[@backingInt(local)].ty));
    try b.statements.append(b.a, .{ .assign = .{
        .place = .of(ref),
        .value = .{ .ref = .{ .region = .erased, .kind = .shared, .place = .of(local) } },
    } });
    return ref;
}

fn unsize(b: anytype, ref: g.Local, dest: T) !g.Operand {
    const out = try b.local(dest);
    try b.statements.append(b.a, .{ .assign = .{
        .place = .of(out),
        .value = .{ .cast = .{ .value = .{ .copy = .of(ref) }, .ty = dest, .kind = .unsize } },
    } });
    return .{ .copy = .of(out) };
}

fn slice(b: anytype, ts: ty.Types, start: u32, elem: T, dest: T) !g.Operand {
    const n: u32 = @intCast(b.operands.items.len - start);
    const len = try numbers.integerTerm(ts, .usize, n);
    const array = try b.local(try ts.make(.{ .array = .{ .len = len, .elem = elem } }));
    try b.statements.append(b.a, .{ .assign = .{ .place = .of(array), .value = .{ .aggregate = .{
        .kind = .{ .array = elem },
        .fields = .{ .start = start, .len = n },
    } } } });
    return unsize(b, try borrow(b, ts, array), dest);
}

const Helper = struct {
    item: T,
    names: ?T,
    values: T,
    elem: T,

    fn init(queue: anytype, def: ids.Def, record: bool, formatter: T, result: T, str: T) !Helper {
        const ts = queue.ts;
        const params = try queue.q.generics(def);
        const args = try queue.scratch.alloc(ty.Arg, params.count());
        for (args, 0..) |*arg, i| {
            if (params.at(@intCast(i)).sort != .region) return error.MissingFormatHelpers;
            arg.* = .of(.region, .re_erased);
        }
        const list = try ts.list(args);
        const sig = ts.items(ts.get(try queue.concrete((try queue.q.signature(def)).sig, list)).sig.tys);
        const count: usize = if (record) 4 else 3;
        if (sig.len != count + 1 or sig[0].term() != formatter or sig[1].term() != str or sig[count].term() != result)
            return error.MissingFormatHelpers;
        const names = if (record) try shared(ts, try ts.make(.{ .slice = .{ .elem = str } })) else null;
        if (names) |t| if (sig[2].term() != t) return error.MissingFormatHelpers;
        const values = sig[count - 1].term();
        const ref = ts.get(values);
        if (ref != .ref or ref.ref.mutability != .not) return error.MissingFormatHelpers;
        const fields = ts.get(ref.ref.ty);
        if (fields != .slice) return error.MissingFormatHelpers;
        const elem = ts.get(fields.slice.elem);
        if (elem != .ref or elem.ref.mutability != .not or ts.tag(elem.ref.ty) != .dynamic) {
            return error.MissingFormatHelpers;
        }
        return .{
            .item = try ts.make(.{ .fn_def = .{ .def = def, .args = list } }),
            .names = names,
            .values = values,
            .elem = fields.slice.elem,
        };
    }
};

pub fn emit(b: anytype, queue: anytype, key: T) !void {
    const q = queue.q;
    const ts = queue.ts;
    const method = ts.get(key).fn_def;
    const t = ts.items(method.args)[0].term();
    const a = ts.get(t).adt;
    const adt = try q.adt(a.def);
    const sig = ts.items(ts.get(try queue.concrete((try q.signature(method.def)).sig, method.args)).sig.tys);
    if (sig.len != 3 or sig[0].term() != try shared(ts, t)) return error.MissingFormatter;
    const result = sig[2].term();
    const formatter = sig[1].term();
    _ = try b.local(result);
    const self = try b.local(sig[0].term());
    const fmt = try b.local(formatter);
    const str = try shared(ts, .prim(.str));
    // Any inherent impl in the formatter's crate can supply the helpers.
    const helpers = try derive.formatterHelpers(q.crateSearch(method.def), method.def);
    var cache = [_]?Helper{ null, null };
    const first = if (adt.kind == .enum_) try b.dispatch(self, adt) else null;
    for (adt.variants, 0..) |variant, v| {
        if (first) |base| b.targets.items[base + v].block = @fromBackingInt(@intCast(b.blocks.items.len));
        const record = variant.shape == .record;
        const slot = &cache[@intFromBool(record)];
        if (slot.* == null) {
            slot.* = try Helper.init(
                queue,
                if (record) helpers.record else helpers.tuple,
                record,
                formatter,
                result,
                str,
            );
        }
        const h = slot.*.?;
        const names = if (h.names) |dest| blk: {
            const start: u32 = @intCast(b.operands.items.len);
            for (variant.fields) |field| try b.operands.append(b.a, name(str, q.name(field)));
            break :blk try slice(b, ts, start, str, dest);
        } else null;
        const start: u32 = @intCast(b.operands.items.len);
        for (variant.fields, 0..) |id, i| {
            const field = try queue.normalized(try q.typeOf(id), a.args);
            const ref = try b.borrow(self, if (first != null) @intCast(v) else null, @intCast(i), field, ts);
            // A reference is sized even when the last field is a slice.
            const value = try unsize(b, try borrow(b, ts, ref), h.elem);
            try b.operands.append(b.a, value);
        }
        const values = try slice(b, ts, start, h.elem, h.values);
        const at: u32 = @intCast(b.operands.items.len);
        try b.operands.appendSlice(b.a, &.{ .{ .copy = .of(fmt) }, name(str, q.name(variant.def)) });
        if (names) |list| try b.operands.append(b.a, list);
        try b.operands.append(b.a, values);
        try b.end(.{ .call = .{
            .callee = .{ .constant = .{ .ty = h.item, .value = .zero_sized } },
            .args = .{ .start = at, .len = if (record) 4 else 3 },
            .dest = .of(.ret),
            .target = @fromBackingInt(@intCast(b.blocks.items.len + 1)),
            .unwind = b.unwind,
        } });
        try b.end(.return_);
    }
    try b.finish(queue, key, 2);
}
