const std = @import("std");
const rust = @import("../mod.zig");
const g = rust.graph;
const T = rust.ty.Term;
const Def = rust.ids.Def;
const Item = @FieldType(@FieldType(g.Constant, "value"), "item");

pub const Promotions = struct {
    ids: std.AutoHashMapUnmanaged(Item, Def) = .empty,

    pub fn put(self: *Promotions, q: anytype, body: g.Body, ref: T, item: Item, args: T) anyerror!Def {
        var key = item;
        key.args = args;
        if (self.ids.get(key)) |id| return id;
        const index = key.promoted orelse return error.InvalidPromotion;
        if (index >= body.promoted.len or key.def != body.owner) return error.InvalidPromotion;
        const b = body.promoted[index];
        if (b.blocks.len != 1 or b.blocks[0].terminator != .return_ or b.statements.len != 2 or b.locals.len != 2) return error.GapPromotionBody;
        const init = b.statements[0];
        const ret = b.statements[1];
        if (init != .assign or ret != .assign or ret.assign.value != .ref or ret.assign.place.local != .ret or ret.assign.place.path.len != 0) return error.GapPromotionBody;
        const borrow = ret.assign.value.ref;
        if (borrow.kind != .shared or borrow.place.path.len != 0 or @backingInt(borrow.place.local) != 1 or !std.meta.eql(borrow.place, init.assign.place)) return error.GapPromotionBody;
        const ty = try q.concrete(b.locals[1].ty, args);
        if (q.ts.tag(ref) != .ref or q.ts.get(ref).ref.ty != ty) return error.InvalidPromotion;
        const info = try q.layout.get(ty);
        if (info.metadata != .none or info.size > std.math.maxInt(u32)) return error.GapPromotionLayout;
        const bytes = try q.scratch.alloc(u8, @intCast(info.size));
        defer q.scratch.free(bytes);
        @memset(bytes, 0);
        switch (init.assign.value) {
            .use => |op| try write(q, op, bytes, ty),
            .aggregate => |ag| {
                const fields = try rust.code.range(g.Operand, b.operands, ag.fields);
                switch (q.ts.get(ty)) {
                    .array => |array| {
                        const stride = (try q.layout.get(array.elem)).size;
                        if (ag.kind != .array or @as(u128, stride) * fields.len != bytes.len) return error.InvalidPromotion;
                        for (fields, 0..) |op, i| try write(q, op, bytes[i * stride ..][0..stride], array.elem);
                    },
                    .tuple => |tuple| {
                        const elems = q.ts.items(tuple.elems);
                        if (ag.kind != .tuple or elems.len != fields.len or info.offsets.len != fields.len) return error.InvalidPromotion;
                        for (elems, fields, info.offsets) |elem, op, off| {
                            const len = (try q.layout.get(elem.term())).size;
                            if (off > bytes.len or len > bytes.len - off) return error.InvalidPromotion;
                            try write(q, op, bytes[off..][0..len], elem.term());
                        }
                    },
                    else => return error.GapPromotionLayout,
                }
            },
            else => return error.GapPromotionBody,
        }
        // This crate index lies outside the closed session and never enters queries.
        const id = try Def.init(@fromBackingInt(@intCast(q.q.db.crates.len)), self.ids.count());
        try q.pool.immutable(id, bytes, info.alignment);
        try self.ids.put(q.a, key, id);
        return id;
    }

    fn write(q: anytype, op: g.Operand, bytes: []u8, ty: T) !void {
        if (op != .constant or op.constant.ty != ty) return error.GapPromotedOperand;
        if (ty == T.unit and op.constant.value == .zero_sized) return;
        if (q.ts.tag(ty) != .prim or op.constant.value != .term or bytes.len > 16) return error.GapPromotedRelocation;
        const term = q.ts.get(op.constant.value.term);
        if (term != .ct_int or term.ct_int.ty != ty) return error.GapPromotedOperand;
        var buf: [16]u8 = undefined;
        const n = term.ct_int;
        inline for (.{ n.w0, n.w1, n.w2, n.w3 }, 0..) |w, i| std.mem.writeInt(u32, buf[i * 4 ..][0..4], w, .little);
        @memcpy(bytes, buf[0..bytes.len]);
    }
};
